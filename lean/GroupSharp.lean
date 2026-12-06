import SharpLog

namespace CrossChar
open Finset Function Matrix MVSixth
noncomputable section

theorem symmetricGroupEnergy {I T F D : Type*} [Fintype I] [Fintype T] [Field F]
    [AddCommGroup D]
    (S : I → I → F) (x y : I → T → F) (fac : ∀ i j, S i j=∑ t, x i t*y j t)
    (ds : ∀ i, S i i ≠ 0) (sym : ∀ i j, S i j ≠ 0 → S j i ≠ 0) (z : I → I → D)
    (dz : ∀ i, z i i ≠ 0) (co : ∀ i j, i ≠ j → S i j ≠ 0 → z i j = 0)
    (n k : ℕ) (hk : k ≤ 2^n) (pos : 0 < Fintype.card I) :
    energy (D:=Fin k) z ≤ sharpLoss (Fintype.card T) n * Fintype.card I^k := by
  let emb (w : Ordered.Word S (n+1)) : Clique S (n+1) := ⟨w.val, by
    intro i j
    by_cases le : Ordered.key _ i ≤ Ordered.key _ j
    · exact w.property i j le
    · exact sym _ _ (w.property j i (by omega))⟩
  have inj : Injective emb := fun _ _ eqn ↦ Subtype.ext (congrArg (fun w : Clique S (n+1) ↦ w.val) eqn)
  have term := (zerosMap (Ordered.valSum S z (n+1)) (value S z (n+1)) emb inj
    (fun _ ↦ rfl) 0).trans (MVSixth.terminal S z dz co n)
  exact Ordered.padDyadic z _ n k hk pos (Ordered.dyadicWithTerminal S x y fac ds z n term)

theorem groupEnergy {I F D : Type*} [Fintype I] [Field F] [AddCommGroup D]
    (U : Matrix I I F) (z : I → I → D) (du : ∀ i, U i i ≠ 0) (dz : ∀ i, z i i ≠ 0)
    (co : ∀ i j, i ≠ j → U i j ≠ 0 → z i j = 0)
    (n k : ℕ) (hk : k ≤ 2^n) (pos : 0 < Fintype.card I) :
    energy (D:=Fin k) z ≤ sharpLoss (U.rank^2) n * Fintype.card I^k := by
  obtain ⟨x,y,fac⟩ := MVFifth.rankFactors U
  let S (i j : I) := U i j*U j i
  let l (i : I) (t : Fin U.rank × Fin U.rank) := x i t.2*y i t.1
  let w (j : I) (t : Fin U.rank × Fin U.rank) := y j t.2*x j t.1
  have f (i j : I) : S i j = ∑ t, l i t*w j t := by
    simp only [S,fac,l,w,Fintype.sum_prod_type,sum_mul,mul_sum]
    apply sum_congr rfl; intro s _
    apply sum_congr rfl; intro t _; ring
  have sz := symmetricGroupEnergy S l w f (fun i ↦ mul_ne_zero (du i) (du i))
    (fun i j h ↦ by simpa only [S,mul_comm] using h) z dz
    (fun i j ne ij ↦ co i j ne (left_ne_zero_of_mul ij)) n k hk pos
  simpa [sq] using sz

theorem subgroupSharpSize {I F D : Type*} [Fintype I] [Field F] [AddCommGroup D]
    (U : Matrix I I F) (z : I → I → D) (H : AddSubgroup (I → D)) [Finite H] (hH : ∀ i, z i ∈ H)
    (du : ∀ i, U i i ≠ 0) (dz : ∀ i, z i i ≠ 0)
    (co : ∀ i j, i ≠ j → U i j ≠ 0 → z i j = 0)
    (n k : ℕ) (hk : k ≤ 2^n) (pos : 0 < Fintype.card I) :
    Fintype.card I^k ≤ Nat.card H*sharpLoss (U.rank^2) n := by
  classical
  let := Fintype.ofFinite H
  let w (i : I) : H := -⟨z i,hH i⟩
  have en := (affineEnergy (P:=Fin k) w z 0 H.subtype (by intro i; simp [w])).trans
    (groupEnergy U z du dz co n k hk pos)
  simpa only [Nat.card_eq_fintype_card] using capacity w k _ pos en

theorem subgroupLog {I F D : Type*} [Fintype I] [Field F] [AddCommGroup D]
    (U : Matrix I I F) (z : I → I → D) (H : AddSubgroup (I → D)) [Finite H] (hH : ∀ i, z i ∈ H)
    (du : ∀ i, U i i ≠ 0) (dz : ∀ i, z i i ≠ 0)
    (co : ∀ i j, i ≠ j → U i j ≠ 0 → z i j = 0) :
    (Nat.log 2 (Fintype.card I))^2 ≤ 14*max (Nat.clog 2 (Nat.card H)) (bits (U.rank^2)) * bits (U.rank^2) := by
  by_cases e : Fintype.card I = 0
  · simp [e]
  apply capLog14; intro n
  exact (subgroupSharpSize U z H hH du dz co n _ le_rfl (Nat.pos_of_ne_zero e)).trans
    (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _))

end
end CrossChar
