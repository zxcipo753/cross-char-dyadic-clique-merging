import PrimeVectors
import Mathlib.Data.Fin.VecNotation

namespace CrossChar.Witness
open CrossChar
def rows : Fin 4 → Fin 3 → ℕ := ![![1,1,1],![1,2,2],![1,1,2],![1,2,1]]
def scaled (m : ℕ) (i : Fin 4) (l : Fin 3) : ZMod m := ↑(m/3 * rows i l)
def gram (m : ℕ) (i j : Fin 4) : ZMod m := inner (scaled m) (scaled m) i j
def diagram (m : ℕ) [NeZero m] :=
  (∀ i j, (gram m i j).val % (m/3) = 0 ∧ (gram m i j).val % 3 =
    (if i=j then 0 else if i.val/2=j.val/2 then 2 else 1)) ∧
  (∀ l, scaled m 0 l + scaled m 1 l = scaled m 2 l + scaled m 3 l)
instance (m : ℕ) [NeZero m] : Decidable (diagram m) := by unfold diagram; infer_instance
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
theorem twelve : diagram 12 := by decide
theorem fifteen : diagram 15 := by decide
theorem thirty : diagram 30 := by decide
end CrossChar.Witness
