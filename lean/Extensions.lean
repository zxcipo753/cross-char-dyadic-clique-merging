import Consequences

namespace CrossChar
open Finset Matrix MVSixth
noncomputable section

/-- Use the logarithm of the complete row space before rounding. -/
theorem matrixLogCapacity {I F D : Type*} [Fintype I] [Field F] [Field D] [Fintype D]
    (U : Matrix I I F) (Z : Matrix I I D) (du : ∀ i, U i i ≠ 0) (dz : ∀ i, Z i i ≠ 0)
    (co : ∀ i j, i ≠ j → U i j ≠ 0 → Z i j = 0) :
    (Nat.log 2 (Fintype.card I))^2 ≤
      14*max (Nat.clog 2 ((Fintype.card D)^Z.rank)) (bits U.rank)*bits U.rank := by
  by_cases e : Fintype.card I = 0
  · simp [e]
  apply capLog14; intro n
  exact (Ordered.matrixSize U Z du dz co n _ le_rfl (Nat.pos_of_ne_zero e)).trans
    (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _))

theorem twoFiniteLog {I F D : Type*} [Fintype I] [Field F] [Fintype F] [Field D] [Fintype D]
    (U : Matrix I I F) (Z : Matrix I I D) (du : ∀ i, U i i ≠ 0) (dz : ∀ i, Z i i ≠ 0)
    (co : ∀ i j, i ≠ j → U i j ≠ 0 → Z i j = 0) :
    (Nat.log 2 (Fintype.card I))^2 ≤ min
      (14*max (Nat.clog 2 ((Fintype.card D)^Z.rank)) (bits U.rank)*bits U.rank)
      (14*max (Nat.clog 2 ((Fintype.card F)^U.rank)) (bits Z.rank)*bits Z.rank) := by
  refine le_min (matrixLogCapacity U Z du dz co) (matrixLogCapacity Z U dz du ?_)
  intro i j ne live
  by_contra nonzero
  exact live (co i j ne nonzero)

/-- Subtract a low-rank template which agrees on all marked off-diagonal entries. -/
theorem templateSize {I F D : Type*} [Fintype I] [Field F] [Field D] [Fintype D]
    (U : Matrix I I F) (B T : Matrix I I D) (du : ∀ i, U i i ≠ 0)
    (dt : ∀ i, T i i ≠ B i i) (co : ∀ i j, i ≠ j → U i j ≠ 0 → T i j = B i j)
    (n k : ℕ) (hk : k ≤ 2^n) (pos : 0 < Fintype.card I) :
    Fintype.card I^k ≤ Fintype.card D^(T.rank+B.rank) * sharpLoss U.rank n := by
  obtain ⟨a,b,t⟩ := MVFifth.rankFactors T
  obtain ⟨x,y,s⟩ := MVFifth.rankFactors B
  have rk := rankOfFeatures (T-B) (fun i ↦ Sum.elim (a i) (fun l ↦ -x i l))
    (fun j ↦ Sum.elim (b j) (y j)) (by
      intro i j
      simp [Fintype.sum_sum_type,t i j,s i j,sub_eq_add_neg,Finset.sum_neg_distrib])
  have h : (T-B).rank ≤ T.rank+B.rank := by simpa using rk
  have cap := Ordered.matrixSize U (T-B) du (fun i ↦ sub_ne_zero.mpr (dt i))
    (fun i j ne ij ↦ sub_eq_zero.mpr (co i j ne ij)) n k hk pos
  exact cap.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Fintype.card_pos h))

/-- Two or more residual values are allowed if their marked-edge labels factor by endpoints. -/
theorem twistedPrimeSize {I : Type*} [Fintype I] {m p q d : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ∣ m) (hq : q ∣ m) (u v : I → Fin d → ZMod m) (a c : I → ZMod q)
    (ha : ∀ i, a i ≠ 0) (hc : ∀ j, c j ≠ 0) (diag : ∀ i, inner u v i i = 0)
    (co : ∀ i j, i ≠ j → reduce hp (inner u v i j) = 0 →
      reduce hq (inner u v i j) = a i*c j)
    (n k : ℕ) (hk : k ≤ 2^n) (pos : 0 < Fintype.card I) :
    Fintype.card I^k ≤ q^d * sharpLoss (primeWidth d p) n := by
  let x (i : I) (l : Fin d) := reduce hp (u i l)
  let y (j : I) (l : Fin d) := reduce hp (v j l)
  let w (i : I) (l : Fin d) := (a i)⁻¹ * reduce hq (u i l)
  let vq (j : I) (l : Fin d) := reduce hq (v j l)
  let U := Matrix.of fun i j ↦ 1 - (inner x y i j)^(p-1)
  let z (i j : I) := c j - (a i)⁻¹ * reduce hq (inner u v i j)
  have ev (i j : I) : inner x y i j = reduce hp (inner u v i j) := by simp only [x,y,inner,map_sum,map_mul]
  have pp : p-1 ≠ 0 := by have h := (Fact.out : p.Prime).two_le; omega
  have du (i : I) : U i i ≠ 0 := by simp [U,ev,diag,zero_pow pp]
  have dz (i : I) : z i i ≠ 0 := by simp [z,diag,hc]
  have cv (i j : I) (ne : i ≠ j) (live : U i j ≠ 0) : z i j = 0 := by
    have eqn : reduce hp (inner u v i j) = 0 := by
      by_contra nz
      exact live (by simp only [U,Matrix.of_apply,ev,ZMod.pow_card_sub_one_eq_one nz,sub_self])
    change c j - (a i)⁻¹ * reduce hq (inner u v i j) = 0
    rw [co i j ne eqn, ← mul_assoc, inv_mul_cancel₀ (ha i), one_mul, sub_self]
  have sz := orderedAffineSize U w (dotHom vq) c z (by
    intro i; funext j
    simp only [z,dotHom,w,vq,inner,map_sum,map_mul,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.sub_apply,Finset.mul_sum,mul_assoc]) du dz cv n k hk pos
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card] at sz
  exact sz.trans (Nat.mul_le_mul_left _ (sharpLossMono (primeFlagRank x y _) n))

end
end CrossChar
