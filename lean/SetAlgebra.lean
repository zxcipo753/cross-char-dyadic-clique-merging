import Mathlib

namespace CrossChar
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A Lucas congruence in the binomial basis, including indices below the full period. -/
theorem choosePeriodic {p : ℕ} [Fact p.Prime] (e x h : ℕ) (lt : h < p^e) :
    (x.choose h : ZMod p) = ((x % p^e).choose h : ℕ) := by
  let w := p^e
  have step (y : ℕ) : ((w+y).choose h : ZMod p) = (y.choose h : ℕ) := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i mem ne
      have neq : i ≠ p^e := by have := Finset.mem_range.mp mem; omega
      have z := (ZMod.natCast_eq_zero_iff _ p).2 (Nat.Prime.dvd_choose_pow (Fact.out : p.Prime) ne neq)
      simp [w,z]
    · simp
  have many (a b : ℕ) : ((a*w+b).choose h : ZMod p) = (b.choose h : ℕ) := by
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.succ_mul,show a*w+w+b = w+(a*w+b) by omega,step,ih]
  have eqn : x / w * w + x % w = x := Nat.div_add_mod' x w
  have result := many (x/w) (x%w)
  rwa [eqn] at result

def offset (w r : ℕ) := (-(r : ZMod w)).val

def binFlag (p e r x : ℕ) : ZMod p :=
  (x + offset (p^e) r + (p^e-1)).choose (p^e-1)

/-- All base-p digits of the lower index are p−1. A shift selects any residue. -/
theorem lucasIndicator {p : ℕ} [Fact p.Prime] (e r x : ℕ) :
    binFlag p e r x = if (x : ZMod (p^e)) = (r : ZMod (p^e)) then 1 else 0 := by
  let w := p^e
  let h := w-1
  let a := x+offset w r+h
  have pos : 0 < w := pow_pos (Fact.out : p.Prime).pos _
  have lt : h < w := by dsimp [h]; omega
  have key : a % w = h ↔ (x : ZMod w) = (r : ZMod w) := by
    have cast : ((a : ℕ) : ZMod w) = x - r + h := by simp [a,offset,sub_eq_add_neg]
    rw [show a % w = h ↔ a ≡ h [MOD w] by simp [Nat.ModEq,Nat.mod_eq_of_lt lt],
      ← ZMod.natCast_eq_natCast_iff,cast]
    simp [sub_eq_zero]
  change (a.choose h : ZMod p) = _
  rw [choosePeriodic e a h lt]
  change ((a % w).choose h : ZMod p) = _
  by_cases eqn : (x : ZMod w) = (r : ZMod w)
  · rw [ite_eq_left eqn,key.mpr eqn,Nat.choose_self,Nat.cast_one]
  · rw [ite_eq_right eqn]
    have ne := mt key.mp eqn
    have small := Nat.mod_lt a pos
    rw [Nat.choose_eq_zero_of_lt (by dsimp [h] at *; omega),Nat.cast_zero]

abbrev Layers (α : Type*) [Fintype α] (h : ℕ) :=
  (s : Fin (h+1)) × (univ.powersetCard s.val : Finset (Finset α))

def setWidth (n h : ℕ) := ∑ s ∈ range (h+1), n.choose s

theorem layerCard (α : Type*) [Fintype α] (h : ℕ) :
    Fintype.card (Layers α h) = setWidth (Fintype.card α) h := by
  classical
  simp [Layers,setWidth,Fintype.card_sigma,Fin.sum_univ_eq_sum_range]

def inc {α : Type*} [DecidableEq α] {F : Type*} [Zero F] [One F]
    (A T : Finset α) : F := if T ⊆ A then 1 else 0

theorem incidenceLayer {α F : Type*} [Fintype α] [DecidableEq α] [Field F]
    (s : ℕ) (A B : Finset α) :
    (∑ T : (univ.powersetCard s : Finset (Finset α)), inc (F:=F) A T * inc B T) =
      ((A ∩ B).card.choose s : F) := by
  classical
  let L := (univ : Finset α).powersetCard s
  have filt : L.filter (fun T ↦ T ⊆ A ∧ T ⊆ B) = (A ∩ B).powersetCard s := by
    ext T; simp [L,Finset.subset_inter_iff]; tauto
  have term (T : Finset α) : inc (F:=F) A T * inc B T =
      if T ⊆ A ∧ T ⊆ B then (1 : F) else 0 := by
    by_cases a : T ⊆ A <;> by_cases b : T ⊆ B <;> simp [inc,a,b]
  change (∑ T : L, _) = _
  simp_rw [term]
  rw [Finset.sum_coe_sort L (fun T ↦ if T ⊆ A ∧ T ⊆ B then (1 : F) else 0), Finset.sum_boole, filt, Finset.card_powersetCard]

/-- Vandermonde expresses a shifted binomial evaluation as a sum of separated features. -/
theorem vandermondeFeatures {α F : Type*} [Fintype α] [DecidableEq α] [Field F]
    (A B : Finset α) (c h : ℕ) :
    (((A ∩ B).card+c).choose h : F) =
      ∑ T : Layers α h, (c.choose (h-T.1.val) : F) * inc A T.2 * inc B T.2 := by
  classical
  unfold Layers
  rw [Fintype.sum_sigma, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Nat.cast_mul,mul_assoc,← Finset.mul_sum,incidenceLayer]
  ring

end
end CrossChar
