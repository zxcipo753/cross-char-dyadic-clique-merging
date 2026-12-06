import PrimeVectors
import SetAlgebra

namespace CrossChar
open Finset Matrix MVSixth
noncomputable section
attribute [local instance] Classical.propDecidable

theorem setFlagRank {I α : Type*} [Fintype I] [Fintype α] [DecidableEq α] {p : ℕ}
    [Fact p.Prime] (e : ℕ) (r : I → ℕ) (A B : I → Finset α) :
    (Matrix.of fun i j ↦ binFlag p e (r j) (A i ∩ B j).card).rank ≤
      setWidth (Fintype.card α) (p^e-1) := by
  classical
  let h := p^e-1
  let x (i : I) (T : Layers α h) : ZMod p := inc (A i) T.2
  let y (j : I) (T : Layers α h) : ZMod p :=
    ((offset (p^e) (r j)+h).choose (h-T.1.val) : ZMod p) * inc (B j) T.2
  rw [← layerCard α]
  apply rankOfFeatures _ x y
  intro i j
  simp only [Matrix.of_apply,binFlag,Nat.add_assoc]
  rw [vandermondeFeatures]
  apply sum_congr rfl
  intro T _
  dsimp only [x,y,h]
  ring

def bitRow {α : Type*} [DecidableEq α] (A : Finset α) (a : α) : ZMod 2 :=
  if a ∈ A then 1 else 0

theorem bitDot {α : Type*} [Fintype α] [DecidableEq α] (A B : Finset α) :
    (∑ l, bitRow A l * bitRow B l) = ((A ∩ B).card : ZMod 2) := by
  classical
  have term (l : α) : bitRow A l * bitRow B l = if l ∈ A ∩ B then 1 else 0 := by
    by_cases a : l ∈ A <;> by_cases b : l ∈ B <;> simp [bitRow,a,b]
  simp only [term,Finset.sum_boole]
  have e : univ.filter (fun l ↦ l ∈ A ∩ B) = A ∩ B := by ext l; simp
  rw [e]

/-- The diagonal residue is allowed to depend on the column. -/
theorem setSystemSize {I : Type*} [Fintype I] {n p : ℕ} [Fact p.Prime]
    (odd : p ≠ 2) (e : ℕ) (r : I → ℕ) (A B : I → Finset (Fin n))
    (diag : ∀ i, (A i ∩ B i).card ≡ r i [MOD 2*p^e])
    (off : ∀ i j, i ≠ j → ¬ (A i ∩ B j).card ≡ r j [MOD 2*p^e])
    (a k : ℕ) (hk : k ≤ 2^a) (pos : 0 < Fintype.card I) :
    Fintype.card I^k ≤ 2^n * sharpLoss (setWidth n (p^e-1)) a := by
  classical
  let U := Matrix.of fun i j ↦ binFlag p e (r j) (A i ∩ B j).card
  let c (j : I) : ZMod 2 := 1+(r j : ZMod 2)
  let z (i j : I) : ZMod 2 := c j - ((A i ∩ B j).card : ZMod 2)
  have cop : Nat.Coprime 2 (p^e) :=
    ((Nat.coprime_primes Nat.prime_two (Fact.out : p.Prime)).mpr (Ne.symm odd)).pow_right _
  have du (i : I) : U i i ≠ 0 := by
    have h := (ZMod.natCast_eq_natCast_iff ..).mpr ((diag i).of_dvd (dvd_mul_left (p^e) 2))
    simp [U,lucasIndicator,h]
  have dz (i : I) : z i i ≠ 0 := by
    have h := (ZMod.natCast_eq_natCast_iff ..).mpr ((diag i).of_dvd (dvd_mul_right 2 (p^e)))
    simp [z,c,h]
  have cv (i j : I) (ij : i ≠ j) (live : U i j ≠ 0) : z i j = 0 := by
    have eqp : ((A i ∩ B j).card : ZMod (p^e)) = r j := by
      by_contra ne; exact live (by simp [U,lucasIndicator,ne])
    have diff : ((A i ∩ B j).card : ZMod 2) ≠ r j := fun eq2 ↦ off i j ij
      ((Nat.modEq_and_modEq_iff_modEq_mul cop).mp
        ⟨(ZMod.natCast_eq_natCast_iff ..).mp eq2,(ZMod.natCast_eq_natCast_iff ..).mp eqp⟩)
    exact (show ∀ x y : ZMod 2, x ≠ y → 1+y-x = 0 by decide) _ _ diff
  have sz := orderedAffineSize U (fun i ↦ bitRow (A i)) (dotHom (fun j ↦ bitRow (B j))) c z
    (by intro i; funext j; simp [z,dotHom,bitDot]) du dz cv a k hk pos
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card] at sz
  have rk := setFlagRank (p:=p) e r A B
  rw [Fintype.card_fin] at rk
  exact sz.trans (Nat.mul_le_mul_left _ (sharpLossMono rk a))

theorem setSystemLog {I : Type*} [Fintype I] {n p : ℕ} [Fact p.Prime]
    (odd : p ≠ 2) (e : ℕ) (r : I → ℕ) (A B : I → Finset (Fin n))
    (diag : ∀ i, (A i ∩ B i).card ≡ r i [MOD 2*p^e])
    (off : ∀ i j, i ≠ j → ¬ (A i ∩ B j).card ≡ r j [MOD 2*p^e]) :
    (Nat.log 2 (Fintype.card I))^2 ≤
      14 * max n (bits (setWidth n (p^e-1))) * bits (setWidth n (p^e-1)) := by
  by_cases h : Fintype.card I = 0
  · simp [h]
  exact capLog14 _ _ _ (fun a ↦ setSystemSize odd e r A B diag off a _ le_rfl (Nat.pos_of_ne_zero h))

end
end CrossChar
