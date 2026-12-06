import SixthCube

namespace CrossChar
open Finset MVSixth
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem amplify (a b : ℕ) (powers : ∀ s : ℕ, a^s ≤ 4*b^s) : a ≤ b := by
  by_contra! lt
  have bern (n : ℕ) : b^(n+1)+(n+1)*b^n ≤ (b+1)^(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have step := Nat.mul_le_mul_right (b+1) ih
      rw [pow_succ (b+1) (n+1)]
      apply le_trans _ step
      simp only [pow_succ]
      nlinarith only [Nat.zero_le ((n+1)*b^n)]
  by_cases bz : b=0
  · have z := powers 1; simp [bz] at z; omega
  let n := 4*b
  have s := (bern n).trans ((Nat.pow_le_pow_left lt (n+1)).trans (powers (n+1)))
  have pos := pow_pos (Nat.pos_of_ne_zero bz) n
  have gt := Nat.mul_lt_mul_of_pos_right (by dsimp [n]; omega : 4*b < b+(n+1)) pos
  rw [pow_succ] at s
  nlinarith

/-- Tensor powers remove the constant in the diagonal-support estimate on each fibre. -/
private theorem fibreRankFinite {A C T F G : Type*} [Fintype A] [Fintype C] [Fintype T] [Fintype G]
    [Field F] (v : A → G) (l w : A → C → T → F)
    (test : A → A → C → F) (fac : ∀ i j c, test i j c = ∑ t, l i c t*w j c t)
    (diag : ∀ i c, test i i c ≠ 0) :
    Fintype.card {p : A × A // v p.1=v p.2} ≤
      Fintype.card T ^ Fintype.card C * Fintype.card {p : A × A // v p.1=v p.2 ∧ ∀ c, test p.1 p.2 c ≠ 0} := by
  classical
  let E := {p : A × A // v p.1=v p.2}
  let M := {p : A × A // v p.1=v p.2 ∧ ∀ c, test p.1 p.2 c ≠ 0}
  apply amplify
  intro s
  let V (u : Fin s → A) (i : Fin s) := v (u i)
  let L (u : Fin s → A) (c : Fin s × C) := l (u c.1) c.2
  let W (u : Fin s → A) (c : Fin s × C) := w (u c.1) c.2
  let B (u u' : Fin s → A) (c : Fin s × C) := test (u c.1) (u' c.1) c.2
  let E' := {p : (Fin s → A) × (Fin s → A) // V p.1=V p.2}
  let M' := {p : (Fin s → A) × (Fin s → A) // V p.1=V p.2 ∧ ∀ c, B p.1 p.2 c≠0}
  let e : E' ≃ (Fin s → E) :=
    { toFun := fun p i ↦ ⟨(p.val.1 i,p.val.2 i),congrFun p.property i⟩
      invFun := fun p ↦ ⟨(fun i ↦ (p i).val.1,fun i ↦ (p i).val.2),funext (fun i ↦ (p i).property)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let m : M' ≃ (Fin s → M) :=
    { toFun := fun p i ↦ ⟨(p.val.1 i,p.val.2 i),congrFun p.property.1 i, fun c ↦ p.property.2 (i,c)⟩
      invFun := fun p ↦ ⟨(fun i ↦ (p i).val.1,fun i ↦ (p i).val.2),
        funext (fun i ↦ (p i).property.1), fun c ↦ (p c.1).property.2 c.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h : Fintype.card E' ≤ 4*Fintype.card T ^ Fintype.card (Fin s × C) * Fintype.card M' := by
    simpa only [E',M',← Nat.card_eq_fintype_card] using
      fibreSupport V L W B (fun a b c ↦ fac _ _ _) (fun a c ↦ diag _ _)
  rw [Fintype.card_congr e,Fintype.card_congr m,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_prod,Fintype.card_fin] at h
  change Fintype.card E^s ≤ 4*(Fintype.card T ^ Fintype.card C * Fintype.card M)^s
  rwa [mul_pow,← pow_mul,Nat.mul_comm (Fintype.card C) s, ← mul_assoc]

/-- Only the finite image of the fibre index is needed. -/
theorem fibreRank {A C T F G : Type*} [Fintype A] [Fintype C] [Fintype T]
    [Field F] (v : A → G) (l w : A → C → T → F)
    (test : A → A → C → F) (fac : ∀ i j c, test i j c = ∑ t, l i c t*w j c t)
    (diag : ∀ i c, test i i c ≠ 0) :
    Fintype.card {p : A × A // v p.1=v p.2} ≤
      Fintype.card T ^ Fintype.card C * Fintype.card {p : A × A // v p.1=v p.2 ∧ ∀ c, test p.1 p.2 c ≠ 0} := by
  classical
  let V (a : A) : Set.range v := ⟨v a,a,rfl⟩
  have h := fibreRankFinite V l w test fac diag
  have eqn (a b : A) : V a = V b ↔ v a = v b := by
    constructor
    · intro e; exact congrArg (fun x : Set.range v ↦ x.val) e
    · intro e; apply Subtype.ext; exact e
  simp only [← Nat.card_eq_fintype_card] at h ⊢
  simpa only [eqn] using h

end
end CrossChar
