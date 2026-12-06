module

public import WitnessTable
public import Mathlib.Algebra.BigOperators.Fin

public section

namespace MVSixth.Witness
open MVFifth

private def bit (r j : ℕ) : B₂ := (r.testBit j).toNat

private theorem bit_xor (r s j : ℕ) :
    bit (r ^^^ s) j = bit r j + bit s j := by
  simp only [bit, Nat.testBit_xor]
  cases r.testBit j <;> cases s.testBit j <;> decide

private def xorSum : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 ^^^ xorSum n (fun k => f k.succ)

private theorem bit_xorSum (n : ℕ) (f : Fin n → ℕ) (j : ℕ) :
    bit (xorSum n f) j = ∑ k, bit (f k) j := by
  induction n with
  | zero => simp [xorSum, bit]
  | succ n ih => rw [xorSum, bit_xor, Fin.sum_univ_succ, ih]

private def selectedRow (i k : Fin 20) : ℕ := if tern i k then invBits k else 0

-- Each row of the product is the XOR of the selected inverse rows.
private theorem unitRows : ∀ i : Fin 20, xorSum 20 (selectedRow i) = 2^i.val := by
  decide +kernel

theorem inverseEntries (i j : Fin 20) :
    (∑ k : Fin 20, ((tern i k).toNat : B₂) * inverseBit k j) =
      (if i = j then (1 : B₂) else 0) := by
  have coordinate (k : Fin 20) : bit (selectedRow i k) j.val =
      ((tern i k).toNat : B₂) * inverseBit k j := by
    cases h : tern i k <;> simp [selectedRow, h, bit, inverseBit]
  have singleton : ∀ a b : Fin 20, bit (2^a.val) b.val =
      (if a = b then (1 : B₂) else 0) := by decide +kernel
  have eq := congrArg (fun r => bit r j.val) (unitRows i)
  simpa only [bit_xorSum, coordinate, singleton] using eq

end MVSixth.Witness
