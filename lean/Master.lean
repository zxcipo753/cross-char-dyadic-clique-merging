import DyadicChoice

namespace CrossChar
open Finset Matrix MVSixth
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A bound on every labelled moment with the actual matrix rank as input. -/
theorem supportEnergy {I F D : Type*} [Fintype I] [Field F] [Fintype D] [AddCommGroup D]
    (U : Matrix I I F) (z : I → I → D) (du : ∀ i, U i i ≠ 0) (dz : ∀ i, z i i ≠ 0)
    (cov : ∀ i j, i ≠ j → U i j ≠ 0 → z i j = 0)
    (n k : ℕ) (hk : k ≤ 2^n) (pos : 0 < Fintype.card I) :
    energy (D := Fin k) z ≤ loss (U.rank^2) n * Fintype.card I ^ k := by
  obtain ⟨x,y,h⟩ := MVFifth.rankFactors U
  simpa using directed U x y h du z dz cov n k hk pos

theorem symmetricEnergy {I F D : Type*} [Fintype I] [Field F] [Fintype D] [AddCommGroup D]
    (U : Matrix I I F) (z : I → I → D) (du : ∀ i, U i i ≠ 0) (dz : ∀ i, z i i ≠ 0)
    (sym : ∀ i j, U i j ≠ 0 → U j i ≠ 0)
    (cov : ∀ i j, i ≠ j → U i j ≠ 0 → z i j = 0)
    (n k : ℕ) (hk : k ≤ 2^n) (pos : 0 < Fintype.card I) :
    energy (D := Fin k) z ≤ loss U.rank n * Fintype.card I ^ k := by
  obtain ⟨x,y,h⟩ := MVFifth.rankFactors U
  simpa using arbitraryOrder U x y h du sym z dz cov n k hk pos

/-- The surcharge for the affine offset is zero for equal-length sums. -/
theorem affineCapacity {I F D H : Type*} [Fintype I] [Field F] [AddCommGroup D] [Fintype D]
    [AddCommGroup H] [Fintype H] (U : Matrix I I F) (w : I → H)
    (phi : H →+ (I → D)) (c : I → D) (z : I → I → D) (hz : ∀ i, z i = c - phi (w i))
    (du : ∀ i, U i i ≠ 0) (dz : ∀ i, z i i ≠ 0)
    (cov : ∀ i j, i ≠ j → U i j ≠ 0 → z i j = 0)
    (n k : ℕ) (hk : k ≤ 2^n) (pos : 0 < Fintype.card I) :
    Fintype.card I ^ k ≤ Fintype.card H * loss (U.rank^2) n :=
  capacity w k _ pos ((affineEnergy (P := Fin k) w z c phi hz).trans
    (supportEnergy U z du dz cov n k hk pos))

theorem disjointSupportSize {I F D : Type*} [Fintype I] [Field F] [Field D] [Fintype D]
    (U : Matrix I I F) (Z : Matrix I I D) (du : ∀ i, U i i ≠ 0) (dz : ∀ i, Z i i ≠ 0)
    (cov : ∀ i j, i ≠ j → U i j ≠ 0 → Z i j = 0)
    (n k : ℕ) (hk : k ≤ 2^n) (pos : 0 < Fintype.card I) :
    Fintype.card I ^ k ≤ Fintype.card D ^ Z.rank * loss (U.rank^2) n := by
  obtain ⟨x,y,h⟩ := MVFifth.rankFactors Z
  have h' := affineCapacity U (fun i ↦ -x i) (dotHom y) 0 Z (by
    intro i; funext j; simp [dotHom, h, Finset.sum_neg_distrib]) du dz cov n k hk pos
  simpa using h'

theorem subgroupSize {I F D : Type*} [Fintype I] [Field F] [Fintype D] [AddCommGroup D]
    (U : Matrix I I F) (z : I → I → D) (H : AddSubgroup (I → D)) (hH : ∀ i, z i ∈ H)
    (du : ∀ i, U i i ≠ 0) (dz : ∀ i, z i i ≠ 0)
    (cov : ∀ i j, i ≠ j → U i j ≠ 0 → z i j = 0)
    (n k : ℕ) (hk : k ≤ 2^n) (pos : 0 < Fintype.card I) :
    Fintype.card I ^ k ≤ Nat.card H * loss (U.rank^2) n := by
  classical
  let := Fintype.ofFinite H
  let w (i : I) : H := -⟨z i,hH i⟩
  simpa only [Nat.card_eq_fintype_card] using
    affineCapacity U w H.subtype 0 z (by intro i; simp [w]) du dz cov n k hk pos

theorem lossMono {a b : ℕ} (ab : a ≤ b) (n : ℕ) : loss a n ≤ loss b n := by
  unfold loss
  gcongr

/-- The generic integer optimization takes the base-two capacity exponent A.
L is any positive integer with flag feature dimension at most 2^L. -/
theorem integerLog (K A h L : ℕ) (hl : 1 ≤ L) (hh : h ≤ 2^L)
    (cap : ∀ n : ℕ, K^(2^n) ≤ 2^A * loss (h^2) n) :
    (Nat.log 2 K)^2 ≤ 196 * max A L * L := by
  obtain ⟨n,fit,small⟩ := dyadicChoice (max A L) L hl (le_max_right _ _)
  let t := 2^n
  have ht : 1 ≤ t := Nat.one_le_two_pow
  have hn : n+1 ≤ t := n.lt_two_pow_self
  have block : 2^(n+1) = 2*t := by rw [pow_succ]; dsimp [t]; omega
  have ba : A ≤ t^2*L := (le_max_left _ _).trans fit
  have hc : (2^(n+1)).choose 2 ≤ 2*t^2 := by
    rw [block, Nat.choose_two_right]
    have b : 2*t*(2*t-1) ≤ 2*(2*t^2) := by
      have a := Nat.mul_le_mul_left (2*t) (Nat.sub_le (2*t) 1)
      nlinarith
    omega
  have hp : (h^2)^((2^(n+1)).choose 2) ≤ 2^(L*2*(2*t^2)) := calc
    _ ≤ ((2^L)^2)^((2^(n+1)).choose 2) := Nat.pow_le_pow_left (Nat.pow_le_pow_left hh _) _
    _ = 2^(L*2*((2^(n+1)).choose 2)) := by rw [pow_mul,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hc)
  have ov : 4^(n+1) = 2^(2*(n+1)) := by rw [pow_mul]; norm_num
  have en : (2^n)^(2^(n+1)) = 2^(n*(2*t)) := by rw [block]; exact (pow_mul ..).symm
  have overhead : 2*(n+1)+n*(2*t) ≤ 2*t^2 := by
    nlinarith [Nat.mul_le_mul_right (2*t) hn]
  have ex : A+2*(n+1)+L*2*(2*t^2)+n*(2*t) ≤ 7*L*t*t := by
    nlinarith [Nat.le_mul_of_pos_right (t^2) hl]
  have bound : K^t ≤ (2^(7*L*t))^t := calc
    _ ≤ 2^A * loss (h^2) n := cap n
    _ ≤ 2^A*(4^(n+1)*2^(L*2*(2*t^2))*(2^n)^(2^(n+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp))
    _ = 2^(A+2*(n+1)+L*2*(2*t^2)+n*(2*t)) := by rw [ov,en]; simp only [pow_add]; ring
    _ ≤ 2^(7*L*t*t) := Nat.pow_le_pow_right (by decide) ex
    _ = _ := pow_mul .. 
  have base := le_of_pow_le_pow_left₀ (by omega : t ≠ 0) (Nat.zero_le _) bound
  have lg := Nat.log_mono_right (b:=2) base
  rw [Nat.log_pow (by decide)] at lg
  change t^2*L ≤ 4*max A L at small
  calc (Nat.log 2 K)^2 ≤ (7*L*t)^2 := Nat.pow_le_pow_left lg 2
       _ = 49*L*(t^2*L) := by ring
       _ ≤ 49*L*(4*max A L) := Nat.mul_le_mul_left _ small
       _ = _ := by ring

def bits (h : ℕ) := Nat.log 2 h + 1

theorem lePowBits (a : ℕ) : a ≤ 2 ^ bits a :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) a).le

theorem capLog (K A h : ℕ) (cap : ∀ n, K^(2^n) ≤ 2^A * loss (h^2) n) :
    (Nat.log 2 K)^2 ≤ 196 * max A (bits h) * bits h :=
  integerLog K A h (bits h) (Nat.succ_pos _) (lePowBits h) cap

theorem disjointSupportLog {I F D : Type*} [Fintype I] [Field F] [Field D] [Fintype D]
    (U : Matrix I I F) (Z : Matrix I I D) (du : ∀ i, U i i ≠ 0) (dz : ∀ i, Z i i ≠ 0)
    (cov : ∀ i j, i ≠ j → U i j ≠ 0 → Z i j = 0) :
    (Nat.log 2 (Fintype.card I))^2 ≤
      196 * max (Nat.clog 2 (Fintype.card D) * Z.rank) (bits U.rank) * bits U.rank := by
  by_cases e : Fintype.card I = 0
  · simp [e]
  apply capLog
  intro n
  apply (disjointSupportSize U Z du dz cov n _ le_rfl (Nat.pos_of_ne_zero e)).trans
  apply Nat.mul_le_mul_right
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

end
end CrossChar
