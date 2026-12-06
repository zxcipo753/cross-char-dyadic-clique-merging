module

public import WitnessInverse
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

public section

namespace MVSixth.Witness
open Finset Matrix MVFifth

private def mat : Matrix (Fin 20) (Fin 20) B₂ := fun i j ↦ (tern i j).toNat
private def inv : Matrix (Fin 20) (Fin 20) B₂ := inverseBit
theorem independent : LinearIndependent B₂ (fun i j ↦ ((tern i j).toNat : B₂)) := by
  have prod : mat * inv = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    unfold mat inv
    exact inverseEntries i j
  apply Fintype.linearIndependent_iff.mpr
  intro g relation i
  have h : Matrix.vecMul g mat = 0 := by
    funext j
    simpa only [Matrix.vecMul, dotProduct, mat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] using congrFun relation j
  have back := Matrix.vecMul_vecMul g mat inv
  rw [h, Matrix.zero_vecMul, prod, Matrix.vecMul_one] at back
  exact congrFun back.symm i
#print axioms canonicalTable
#print axioms flagBits
#print axioms rawRealization
#print axioms marks
#print axioms collision
#print axioms pivots
#print axioms independent
end MVSixth.Witness
