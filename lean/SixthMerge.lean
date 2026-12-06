import SixthCube
namespace MVSixth
open Finset Function
noncomputable section
attribute [local instance] Classical.propDecidable

/-- One stage of the clique iteration, including the fibre count on ordered words. -/
theorem merge {I T F G : Type*} [Fintype I] [Fintype T] [Fintype G] [Field F] [AddCommGroup G]
    (S : I → I → F) (x y : I → T → F) (fac : ∀ i j, S i j=∑ t, x i t*y j t)
    (sym : ∀ i j, S i j≠0 → S j i≠0) (z : I → G) (m n : ℕ) :
    zeros (n+1) (value S z m) ≤
      4*(Fintype.card T)^(2^n * 2^m * 2^m) * zeros n (value S z (m+1)) := by
  classical
  let A := Slot n → Clique S m
  let C := Slot n × Slot m × Slot m
  let v (a : A) := alt n (fun i ↦ value S z m (a i))
  let test (a b : A) (c : C) := S ((a c.1).val c.2.1) ((b c.1).val c.2.2)
  let L (a : A) (c : C) := x ((a c.1).val c.2.1)
  let W (a : A) (c : C) := y ((a c.1).val c.2.2)
  let E := {p : A × A // v p.1=v p.2}
  let M := {p : A × A // v p.1=v p.2 ∧ ∀ c, test p.1 p.2 c≠0}
  let cut (u : {f : Slot (n+1) → Clique S m // alt (n+1) (fun i ↦ value S z m (f i))=0}) : E :=
    ⟨(fun i ↦ u.val (Sum.inl i),fun i ↦ u.val (Sum.inr i)),sub_eq_zero.mp ((altSucc _ _).symm.trans u.property)⟩
  have cutInj : Injective cut := by
    intro p q e; apply Subtype.ext; funext i
    rcases i with i|i
    · exact congrFun (congrArg (fun u : E ↦ u.val.1) e) i
    · exact congrFun (congrArg (fun u : E ↦ u.val.2) e) i
  let join (p : M) (i : Slot n) : Clique S (m+1) :=
    ⟨Sum.elim (p.val.1 i).val (p.val.2 i).val,by
      intro j k; rcases j with j|j <;> rcases k with k|k
      · exact (p.val.1 i).property j k
      · exact p.property.2 (i,j,k)
      · exact sym _ _ (p.property.2 (i,k,j))
      · exact (p.val.2 i).property j k⟩
  have evalJoin (p : M) (i : Slot n) :
      value S z (m+1) (join p i) = value S z m (p.val.1 i) - value S z m (p.val.2 i) :=
    altSucc _ _
  let pack (p : M) : {f : Slot n → Clique S (m+1) // alt n (fun i ↦ value S z (m+1) (f i))=0} :=
    ⟨join p,by simp only [evalJoin,altSub]; exact sub_eq_zero.mpr p.property.1⟩
  have packInj : Injective pack := by
    intro p q e; apply Subtype.ext
    have eqn := congrArg Subtype.val e
    apply Prod.ext
    · funext i; apply Subtype.ext; funext j
      exact congrArg (fun u : Slot n → Clique S (m+1) ↦ (u i).val (Sum.inl j)) eqn
    · funext i; apply Subtype.ext; funext j
      exact congrArg (fun u : Slot n → Clique S (m+1) ↦ (u i).val (Sum.inr j)) eqn
  have support := fibreSupport v L W test (fun i j c ↦ fac _ _) (fun a c ↦ (a c.1).property _ _)
  have cardC : Fintype.card C = 2^n*2^m*2^m := by simp [C,Nat.mul_assoc]
  rw [cardC] at support
  exact (Fintype.card_le_of_injective cut cutInj).trans
    (support.trans (Nat.mul_le_mul_left _ (Fintype.card_le_of_injective pack packInj)))

/-- Each merge at inner depth m and remaining outer height n costs only one
rank-support factor per cross test. The combined exponent counts all cross pairs. -/
theorem iterate {I T F G : Type*} [Fintype I] [Fintype T] [Fintype G] [Field F] [AddCommGroup G]
    (S : I → I → F) (x y : I → T → F) (fac : ∀ i j, S i j=∑ t, x i t*y j t)
    (sym : ∀ i j, S i j≠0 → S j i≠0) (z : I → G) (m n : ℕ) :
    zeros n (value S z m) ≤
      4^n * (Fintype.card T)^((2^m)^2*((2^n).choose 2)) * zeros 0 (value S z (m+n)) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have h := (merge S x y fac sym z m n).trans
      (Nat.mul_le_mul_left _ (ih (m+1)))
    have ch : (2^(n+1)).choose 2 = 2^n + 4*((2^n).choose 2) := by
      have step (q : ℕ) : (q+1).choose 2 = q+q.choose 2 := by
        rw [Nat.choose_succ_succ,Nat.choose_one_right]
      have dup (q : ℕ) : (q*2).choose 2=q+4*q.choose 2 := by
        induction q with
        | zero => decide
        | succ q ihq =>
          rw [show (q+1)*2=q*2+1+1 by omega,step,step,step,ihq]; omega
      rw [pow_succ]; exact dup _
    have ex : 2^n*2^m*2^m + (2^(m+1))^2*((2^n).choose 2) = (2^m)^2*((2^(n+1)).choose 2) := by
      rw [ch,pow_succ]; ring
    rw [show m+1+n=m+(n+1) by omega] at h
    apply h.trans
    apply le_of_eq
    rw [←ex,pow_add (Fintype.card T),pow_succ 4 n]
    ring

#print axioms merge
#print axioms iterate
end
end MVSixth
