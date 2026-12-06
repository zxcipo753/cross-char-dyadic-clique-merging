import SixthMoment
namespace MVSixth
open Finset Function
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Symmetrizing the directed flag costs a square in the feature dimension. -/
theorem directed {I T F D : Type*} [Fintype I] [Fintype T] [Field F] [AddCommGroup D] [Fintype D]
    (U : I → I → F) (x y : I → T → F) (fac : ∀ i j, U i j=∑ t, x i t*y j t)
    (du : ∀ i, U i i≠0) (z : I → I → D) (dz : ∀ i, z i i≠0)
    (cover : ∀ i j, i≠j → U i j≠0 → z i j=0) (n k : ℕ) (le : k≤2^n) (non : 0<Fintype.card I) :
    energy (D:=Fin k) z ≤ loss ((Fintype.card T)^2) n*(Fintype.card I)^k := by
  let S (i j:I) := U i j * U j i
  let l (i : I) (t : T×T) := x i t.2 * y i t.1
  let w (j : I) (t : T×T) := y j t.2 * x j t.1
  have f (i j : I) : S i j=∑ t, l i t*w j t := by
    simp only [S,fac,l,w,Fintype.sum_prod_type,sum_mul,mul_sum]
    apply sum_congr rfl; intro s _
    apply sum_congr rfl; intro t _; ring
  have sym (i j : I) (h : S i j≠0) : S j i≠0 := by simpa only [S,mul_comm] using h
  have a := arbitraryOrder S l w f (fun i ↦ mul_ne_zero (du i) (du i)) sym z dz
    (fun i j ne h ↦ cover i j ne (left_ne_zero_of_mul h)) n k le non
  simpa only [Fintype.card_prod,sq] using a

theorem affineEnergy {I P G H : Type*} [Fintype I] [Fintype P] [AddCommGroup G] [AddCommGroup H]
    (raw : I → G) (v : I → H) (c : H) (f : G →+ H) (eqn : ∀ i, v i=c-f (raw i)) :
    energy (D:=P) raw ≤ energy (D:=P) v := by
  classical
  have tr (p : P→I) : (∑ i,v (p i)) = (∑ _i : P,c)-f (∑ i,raw (p i)) := by
    simp only [eqn,sum_sub_distrib,map_sum]
  let g (a : {t : (P→I) × (P→I) // (∑ i,raw (t.1 i))=∑ i,raw (t.2 i)}) :
      {t : (P→I) × (P→I) // (∑ i,v (t.1 i))=∑ i,v (t.2 i)} :=
    ⟨a.val,by rw [tr,tr,a.property]⟩
  apply Fintype.card_le_of_injective g
  intro a b e
  exact Subtype.ext (congrArg (fun t : {t : (P→I) × (P→I) // (∑ i,v (t.1 i))=∑ i,v (t.2 i)} ↦ t.val) e)

def dotHom {I L F : Type*} [Fintype L] [Field F] (y : I → L → F) : (L→F) →+ (I→F) where
  toFun v j := ∑ t,v t*y j t
  map_zero' := by ext j; simp
  map_add' v w := by ext j; simp [add_mul,sum_add_distrib]

/-- The finite size inequality with independent alphabet and flag dimensions. -/
theorem capacity {I G : Type*} [Fintype I] [Fintype G] [AddCommGroup G] (z : I → G)
    (k C : ℕ) (ne : 0<Fintype.card I) (bound : energy (D:=Fin k) z ≤ C*(Fintype.card I)^k) :
    (Fintype.card I)^k ≤ Fintype.card G*C := by
  have h := (groupLower (P:=Fin k) z).trans (Nat.mul_le_mul_left _ bound)
  rw [Fintype.card_fin,sq,←mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (pow_pos ne _)

#print axioms directed
#print axioms affineEnergy
#print axioms capacity
end
end MVSixth
