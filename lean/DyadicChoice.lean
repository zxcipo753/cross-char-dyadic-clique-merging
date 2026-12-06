import SixthFlags
namespace MVSixth
open Finset
noncomputable section

theorem dyadicChoice (D L : ℕ) (lo : 1≤L) (hi : L≤D) :
    ∃ n : ℕ, D≤(2^n)^2*L ∧ (2^n)^2*L≤4*D := by
  classical
  have ex : ∃ n : ℕ, D≤(2^n)^2*L := by
    refine ⟨D,?_⟩
    have large := D.lt_two_pow_self
    have pos : 1≤2^D := Nat.one_le_two_pow
    calc D ≤ 2^D := large.le
         _ ≤ (2^D)^2 := by nlinarith
         _ ≤ (2^D)^2*L := Nat.le_mul_of_pos_right _ lo
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  cases hn : Nat.find ex with
  | zero => simp; omega
  | succ j =>
    have earlier : j < Nat.find ex := by omega
    have small := Nat.find_min ex earlier
    rw [pow_succ]
    calc (2^j*2)^2*L = 4*((2^j)^2*L) := by ring
         _ ≤ 4*D := Nat.mul_le_mul_left 4 (by omega)

end
end MVSixth
