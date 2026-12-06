import SixthMerge
import SixthTerminal

namespace MVSixth
open Finset Function
noncomputable section
attribute [local instance] Classical.propDecidable

def loss (r n : ℕ) : ℕ := 4^(n+1)*r^((2^(n+1)).choose 2)*(2^n)^(2^(n+1))

theorem zerosMap {A B G : Type*} [Fintype A] [Fintype B] [AddCommGroup G]
    (z : A→G) (v : B→G) (g : A→B) (inj : Injective g) (ok : ∀ i, v (g i)=z i) (n : ℕ) :
    zeros n z≤zeros n v := by
  classical
  let f (u : {p : Slot n→A // alt n (fun i ↦ z (p i))=0}) :
      {p : Slot n→B // alt n (fun i ↦ v (p i))=0} :=
    ⟨fun i ↦ g (u.val i),by simpa only [ok] using u.property⟩
  apply Fintype.card_le_of_injective f
  intro a b e; apply Subtype.ext; funext i
  exact inj (congrArg (fun t ↦ (Subtype.val t : Slot n→B) i) e)

/-- A symmetric flag of factor dimension r and test rows separating its cliques
control the full moment at every dyadic order. -/
theorem dyadic {I T F D : Type*} [Fintype I] [Fintype T] [Field F] [AddCommGroup D] [Fintype D]
    (S : I → I → F) (x y : I → T → F) (fac : ∀ i j, S i j=∑ t, x i t*y j t)
    (ds : ∀ i, S i i≠0) (sym : ∀ i j, S i j≠0 → S j i≠0) (z : I → I → D)
    (dz : ∀ i, z i i≠0) (cov : ∀ i j, i≠j → S i j≠0 → z i j=0) (n : ℕ) :
    energy (D:=Slot n) z ≤ loss (Fintype.card T) n*(Fintype.card I)^(2^n) := by
  classical
  let atom (i : I) : Clique S 0 := ⟨fun _ ↦ i,fun _ _ ↦ ds _⟩
  have inc : zeros (n+1) z≤zeros (n+1) (value S z 0) := by
    exact zerosMap z _ atom (fun _ _ e ↦ congrArg (fun u : Clique S 0 ↦ u.val ()) e)
      (fun i ↦ by simp only [value,alt0,atom]) _
  have a := iterate S x y fac sym z 0 (n+1)
  let scale := 4^(n+1)*(Fintype.card T)^((2^(n+1)).choose 2)
  have step : zeros (n+1) (value S z 0) ≤ scale*zeros 0 (value S z (n+1)) := by
    rw [show 0+(n+1)=n+1 by omega] at a
    simpa only [scale,pow_zero,one_pow,one_mul] using a
  apply ((energyToZeros n z).trans (inc.trans step)).trans
  apply (Nat.mul_le_mul_left scale (terminal S z dz cov n)).trans
  apply le_of_eq
  dsimp only [scale,loss]; ring

/-- Reindexing and adding matching labels on the two sides preserves a collision. -/
theorem pad {D L H : Type} {A G : Type*} [Fintype A] [Fintype D] [Fintype L] [Fintype H]
    [AddCommGroup G] (z : A → G) (e : H ≃ D ⊕ L) :
    energy (D:=D) z * (Fintype.card A)^(Fintype.card L) ≤ energy (D:=H) z := by
  classical
  let E (P : Type) [Fintype P] := {t : (P→A) × (P→A) // (∑ i, z (t.1 i))=∑ i, z (t.2 i)}
  let fill (x : D→A) (t : L→A) (i : H) := Sum.elim x t (e i)
  have eqn (x : D→A) (t : L→A) : (∑ i, z (fill x t i))=(∑ i,z (x i)) + ∑ i,z (t i) := by
    rw [show (∑ i, z (fill x t i)) = ∑ j : D ⊕ L, z (Sum.elim x t j) from e.sum_comp (fun j ↦ z (Sum.elim x t j))]
    simp [Fintype.sum_sum_type]
  let f (q : E D × (L → A)) : E H :=
    ⟨(fill q.1.val.1 q.2,fill q.1.val.2 q.2),by rw [eqn,eqn,q.1.property]⟩
  have inj : Injective f := by
    intro q s h
    have bot (w : D ⊕ L) := congrArg (fun p : E H ↦ p.val.1 (e.symm w)) h
    have top (w : D ⊕ L) := congrArg (fun p : E H ↦ p.val.2 (e.symm w)) h
    simp only [f,fill,Equiv.apply_symm_apply] at bot top
    apply Prod.ext
    · apply Subtype.ext; apply Prod.ext <;> funext i
      · exact bot (Sum.inl i)
      · exact top (Sum.inl i)
    · funext i; exact bot (Sum.inr i)
  have cap := Fintype.card_le_of_injective f inj
  simpa only [energy,E,Fintype.card_prod,Fintype.card_fun] using cap

theorem arbitraryOrder {I T F D : Type*} [Fintype I] [Fintype T] [Field F] [AddCommGroup D] [Fintype D]
    (S : I → I → F) (x y : I → T → F) (fac : ∀ i j, S i j=∑ t, x i t*y j t)
    (ds : ∀ i, S i i≠0) (sym : ∀ i j, S i j≠0 → S j i≠0) (z : I → I → D)
    (dz : ∀ i, z i i≠0) (cov : ∀ i j, i≠j → S i j≠0 → z i j=0)
    (n k : ℕ) (le : k≤2^n) (hi : 0<Fintype.card I) :
    energy (D:=Fin k) z ≤ loss (Fintype.card T) n*(Fintype.card I)^k := by
  classical
  let e : Slot n ≃ Fin k ⊕ Fin (2^n-k) := Fintype.equivOfCardEq (by simp; omega)
  have cap := (pad z e).trans (dyadic S x y fac ds sym z dz cov n)
  rw [Fintype.card_fin] at cap
  have add : k+(2^n-k)=2^n := by omega
  have mul : loss (Fintype.card T) n*(Fintype.card I)^(2^n) =
      loss (Fintype.card T) n*(Fintype.card I)^k*(Fintype.card I)^(2^n-k) := by
    rw [mul_assoc,←pow_add,add]
  rw [mul] at cap
  exact Nat.le_of_mul_le_mul_right cap (pow_pos hi _)

/-- Directed paired marks form a subtype of the full collision set. -/
def marked {P I G : Type*} [Fintype P] [Fintype I] [AddCommGroup G]
    (z : I → G) (U : I → I → Prop) : ℕ :=
  Fintype.card {t : (P→I) × (P→I) //
    (∑ i,z (t.1 i))=(∑ i,z (t.2 i)) ∧ ∀ i, U (t.2 i) (t.1 i)}

theorem markedLe {P I G : Type*} [Fintype P] [Fintype I] [AddCommGroup G]
    (z : I → G) (U : I → I → Prop) : marked (P:=P) z U ≤ energy (D:=P) z := by
  classical
  apply Fintype.card_le_of_injective (fun t ↦ ⟨t.val,t.property.1⟩)
  intro p q e; exact Subtype.ext (congrArg (fun t : {a : (P→I) × (P→I) // (∑ i,z (a.1 i))=∑ i,z (a.2 i)} ↦ t.val) e)

theorem groupLower {P I G : Type*} [Fintype P] [Fintype I] [Fintype G] [AddCommGroup G]
    (z : I → G) : ((Fintype.card I)^(Fintype.card P))^2 ≤ Fintype.card G * energy (D:=P) z := by
  classical
  let f (x : P → I) := ∑ i,z (x i)
  let L (s : G) := {x : P → I // f x=s}
  let E := {t : (P→I) × (P→I) // f t.1=f t.2}
  let eqv : E ≃ Σ s, L s × L s :=
    { toFun := fun p ↦ ⟨f p.val.2, ⟨p.val.1,p.property⟩, ⟨p.val.2,rfl⟩⟩
      invFun := fun p ↦ ⟨(p.2.1.val,p.2.2.val),p.2.1.property.trans p.2.2.property.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := by rintro ⟨s,⟨x,hx⟩,⟨y,hy⟩⟩; cases hy; rfl }
  have e : energy (D:=P) z = ∑ s, (Fintype.card (L s))^2 := by
    have h := Fintype.card_congr eqv
    simpa only [energy,E,f,Fintype.card_sigma,Fintype.card_prod,sq] using h
  have total := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma,Fintype.card_fun] at total
  rw [e,←total]
  simpa using sq_sum_le_card_mul_sum_sq (s:=(univ : Finset G)) (f:=fun s ↦ Fintype.card (L s))

#print axioms dyadic
#print axioms arbitraryOrder
#print axioms markedLe
#print axioms groupLower
end
end MVSixth
