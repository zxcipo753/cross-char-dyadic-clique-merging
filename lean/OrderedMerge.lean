import Master
import SharpSupport

namespace CrossChar.Ordered
open Finset Function MVSixth
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Interleave left and right children at each previous leaf position. -/
def key : (n : ℕ) → Slot n → ℕ
  | 0, _ => 0
  | n+1, Sum.inl i => 2*key n i
  | n+1, Sum.inr i => 2*key n i+1

def Word {I F : Type*} [Zero F] (U : I → I → F) (m : ℕ) :=
  {f : Slot m → I // ∀ i j, key m i ≤ key m j → U (f i) (f j) ≠ 0}

noncomputable instance wordFintype {I F : Type*} [Fintype I] [Zero F]
    (U : I → I → F) (m : ℕ) : Fintype (Word U m) := by classical unfold Word; infer_instance

def valSum {I F G : Type*} [Zero F] [AddCommGroup G] (S : I → I → F) (z : I → G)
    (m : ℕ) (f : Word S m) := alt m (fun i ↦ z (f.val i))

/-- One stage of the clique iteration, including the fibre count on ordered words. -/
theorem merge {I T F G : Type*} [Fintype I] [Fintype T] [Field F] [AddCommGroup G]
    (S : I → I → F) (x y : I → T → F) (fac : ∀ i j, S i j=∑ t, x i t*y j t)
    (z : I → G) (m n : ℕ) :
    zeros (n+1) (valSum S z m) ≤
      (Fintype.card T)^(2^n * 2^m * 2^m) * zeros n (valSum S z (m+1)) := by
  classical
  let A := Slot n → Word S m
  let C := Slot n × Slot m × Slot m
  let v (a : A) := alt n (fun i ↦ valSum S z m (a i))
  let test (a b : A) (c : C) :=
    if key m c.2.1 ≤ key m c.2.2 then S ((a c.1).val c.2.1) ((b c.1).val c.2.2)
    else S ((b c.1).val c.2.2) ((a c.1).val c.2.1)
  let L (a : A) (c : C) :=
    if key m c.2.1 ≤ key m c.2.2 then x ((a c.1).val c.2.1) else y ((a c.1).val c.2.1)
  let W (a : A) (c : C) :=
    if key m c.2.1 ≤ key m c.2.2 then y ((a c.1).val c.2.2) else x ((a c.1).val c.2.2)
  let E := {p : A × A // v p.1=v p.2}
  let M := {p : A × A // v p.1=v p.2 ∧ ∀ c, test p.1 p.2 c≠0}
  let cut (u : {f : Slot (n+1) → Word S m // alt (n+1) (fun i ↦ valSum S z m (f i))=0}) : E :=
    ⟨(fun i ↦ u.val (Sum.inl i),fun i ↦ u.val (Sum.inr i)),sub_eq_zero.mp ((altSucc _ _).symm.trans u.property)⟩
  have cutInj : Injective cut := by
    intro p q e; apply Subtype.ext; funext i
    rcases i with i|i
    · exact congrFun (congrArg (fun u : E ↦ u.val.1) e) i
    · exact congrFun (congrArg (fun u : E ↦ u.val.2) e) i
  let join (p : M) (i : Slot n) : Word S (m+1) :=
    ⟨Sum.elim (p.val.1 i).val (p.val.2 i).val,by
      intro j k h; rcases j with j|j <;> rcases k with k|k
      · exact (p.val.1 i).property j k (by simp only [key] at h; omega)
      · have le : key m j ≤ key m k := by simp only [key] at h; omega
        simpa only [test,ite_eq_left le,Sum.elim_inl,Sum.elim_inr] using p.property.2 (i,j,k)
      · have lt : ¬ key m k ≤ key m j := by simp only [key] at h; omega
        simpa only [test,ite_eq_right lt,Sum.elim_inl,Sum.elim_inr] using p.property.2 (i,k,j)
      · exact (p.val.2 i).property j k (by simp only [key] at h; omega)⟩
  have evalJoin (p : M) (i : Slot n) :
      valSum S z (m+1) (join p i) = valSum S z m (p.val.1 i) - valSum S z m (p.val.2 i) :=
    altSucc _ _
  let pack (p : M) : {f : Slot n → Word S (m+1) // alt n (fun i ↦ valSum S z (m+1) (f i))=0} :=
    ⟨join p,by simp only [evalJoin,altSub]; exact sub_eq_zero.mpr p.property.1⟩
  have packInj : Injective pack := by
    intro p q e; apply Subtype.ext
    have eqn := congrArg Subtype.val e
    apply Prod.ext
    · funext i; apply Subtype.ext; funext j
      exact congrArg (fun u : Slot n → Word S (m+1) ↦ (u i).val (Sum.inl j)) eqn
    · funext i; apply Subtype.ext; funext j
      exact congrArg (fun u : Slot n → Word S (m+1) ↦ (u i).val (Sum.inr j)) eqn
  have ft (a b : A) (c : C) : test a b c = ∑ t,L a c t*W b c t := by
    by_cases h : key m c.2.1 ≤ key m c.2.2
    · simp only [L,W,test,ite_eq_left h,fac]
    · simp only [L,W,test,ite_eq_right h,fac]; apply sum_congr rfl; intro t _; exact mul_comm _ _
  have dg (a : A) (c : C) : test a a c ≠ 0 := by
    unfold test; split
    · exact (a c.1).property _ _ ‹_›
    · exact (a c.1).property _ _ (by omega)
  have support := fibreRank v L W test ft dg
  have cardC : Fintype.card C = 2^n*2^m*2^m := by simp [C,Nat.mul_assoc]
  rw [cardC] at support
  exact (Fintype.card_le_of_injective cut cutInj).trans
    (support.trans (Nat.mul_le_mul_left _ (Fintype.card_le_of_injective pack packInj)))

/-- Each merge at inner depth m and remaining outer height n costs only one
rank-support factor per cross test. The combined exponent counts all cross pairs. -/
theorem iterate {I T F G : Type*} [Fintype I] [Fintype T] [Field F] [AddCommGroup G]
    (S : I → I → F) (x y : I → T → F) (fac : ∀ i j, S i j=∑ t, x i t*y j t)
    (z : I → G) (m n : ℕ) :
    zeros n (valSum S z m) ≤
      (Fintype.card T)^((2^m)^2*((2^n).choose 2)) * zeros 0 (valSum S z (m+n)) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have h := (merge S x y fac z m n).trans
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
    rw [←ex,pow_add (Fintype.card T)]
    ring

end
end CrossChar.Ordered
