import OrderedEnergy

namespace CrossChar
open Finset Matrix MVSixth
noncomputable section

theorem orderedAffineSize {I F D H : Type*} [Fintype I] [Field F] [Field D]
    [AddCommGroup H] [Fintype H] (U : Matrix I I F) (w : I → H)
    (phi : H →+ (I → D)) (c : I → D) (z : I → I → D) (hz : ∀ i, z i = c - phi (w i))
    (du : ∀ i, U i i ≠ 0) (dz : ∀ i, z i i ≠ 0)
    (cov : ∀ i j, i ≠ j → U i j ≠ 0 → z i j = 0)
    (n k : ℕ) (hk : k ≤ 2^n) (pos : 0 < Fintype.card I) :
    Fintype.card I ^ k ≤ Fintype.card H * sharpLoss U.rank n :=
  capacity w k _ pos ((affineEnergy (P := Fin k) w z c phi hz).trans
    (Ordered.matrixEnergy U z du dz cov n k hk pos))

/-- A dyadic optimization for the unsquared flag. All logarithms here are integer logarithms. -/
theorem integerLog14 (K A h L : ℕ) (hl : 1 ≤ L) (hh : h ≤ 2^L)
    (cap : ∀ n : ℕ, K^(2^n) ≤ 2^A * sharpLoss h n) :
    (Nat.log 2 K)^2 ≤ 14 * max A L * L := by
  by_cases kz : K=0
  · simp [kz]
  let g := Nat.log 2 K
  have low : 2^g ≤ K := Nat.pow_log_le_self 2 kz
  have c0 := cap 0
  have smallK : K ≤ 2^A*h := by simpa [sharpLoss] using c0
  by_cases sm : A ≤ 6*L
  · have log1 : g ≤ A+L := by
      apply (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
      calc 2^g ≤ 2^A*h := low.trans smallK
           _ ≤ 2^A*2^L := Nat.mul_le_mul_left _ hh
           _ = 2^(A+L) := (pow_add ..).symm
    change g^2 ≤ _
    have a1 := Nat.mul_le_mul_right L (le_max_left A L)
    have l1 := Nat.mul_le_mul_right L (le_max_right A L)
    nlinarith only [Nat.pow_le_pow_left log1 2,Nat.mul_le_mul_right A sm,a1,l1]
  · obtain ⟨n,fit,small⟩ := dyadicChoice A (6*L) (by omega) (by omega)
    let t := 2^n
    let x := 6*L*t^2
    have lo : A ≤ x := by simpa [x,t,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using fit
    have hi : x ≤ 4*A := by simpa [x,t,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using small
    have block : 2^(n+1)=2*t := by rw [pow_succ]; dsimp [t]; omega
    have hc : (2^(n+1)).choose 2 ≤ 2*t^2 := by
      rw [block,Nat.choose_two_right]
      have b : 2*t*(2*t-1) ≤ 2*(2*t^2) := by
        nlinarith [Nat.mul_le_mul_left (2*t) (Nat.sub_le (2*t) 1)]
      omega
    have hp : h^((2^(n+1)).choose 2) ≤ 2^(L*(2*t^2)) := calc
      _ ≤ (2^L)^((2^(n+1)).choose 2) := Nat.pow_le_pow_left hh _
      _ = 2^(L*((2^(n+1)).choose 2)) := (pow_mul ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hc)
    have en : (2^n)^(2^(n+1)) = 2^(n*(2*t)) := by rw [block]; exact (pow_mul ..).symm
    have nt (j : ℕ) : 2*j ≤ 2^j := by
      induction j with
      | zero => decide
      | succ j ih =>
        cases j with
        | zero => decide
        | succ j => rw [pow_succ 2 (j+1)]; omega
    have gt : g*t ≤ A+3*L*t^2 := by
      apply (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
      calc 2^(g*t) = (2^g)^t := pow_mul ..
           _ ≤ K^t := Nat.pow_le_pow_left low _
           _ ≤ 2^A * sharpLoss h n := cap n
           _ ≤ 2^A*(2^(L*(2*t^2))*(2^n)^(2^(n+1))) :=
             Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp)
           _ = 2^(A+L*(2*t^2)+n*(2*t)) := by rw [en]; simp only [pow_add]; ring
           _ ≤ 2^(A+3*L*t^2) := by
             apply Nat.pow_le_pow_right (by decide)
             have z : 2*n ≤ t := nt n
             nlinarith only [Nat.mul_le_mul_right t z, Nat.le_mul_of_pos_right (t^2) hl]
    have quad : (2*A+x)^2 ≤ 9*A*x := by
      zify at lo hi ⊢
      nlinarith [mul_nonneg (show 0 ≤ (x:ℤ)-A by omega) (show 0 ≤ 4*(A:ℤ)-x by omega)]
    have g2 : 2*(g*t) ≤ 2*A+x := by dsimp only [x]; nlinarith only [gt]
    have cmp := (Nat.pow_le_pow_left g2 2).trans quad
    have cmp' : g^2*t^2 ≤ (14*A*L)*t^2 := by
      dsimp only [x] at cmp
      nlinarith only [cmp, Nat.zero_le (A*L*t^2)]
    have pos : 0 < t^2 := pow_pos (by dsimp [t]; positivity) _
    rw [max_eq_left (by omega : L ≤ A)]
    exact Nat.le_of_mul_le_mul_right cmp' pos

theorem capLog14 (K A h : ℕ) (cap : ∀ n, K^(2^n) ≤ 2^A * sharpLoss h n) :
    (Nat.log 2 K)^2 ≤ 14 * max A (bits h) * bits h :=
  integerLog14 K A h (bits h) (Nat.succ_pos _) (lePowBits h) cap

theorem matrixLog14 {I F D : Type*} [Fintype I] [Field F] [Field D] [Fintype D]
    (U : Matrix I I F) (Z : Matrix I I D) (du : ∀ i, U i i ≠ 0) (dz : ∀ i, Z i i ≠ 0)
    (cov : ∀ i j, i ≠ j → U i j ≠ 0 → Z i j = 0) :
    (Nat.log 2 (Fintype.card I))^2 ≤
      14 * max (Nat.clog 2 (Fintype.card D) * Z.rank) (bits U.rank) * bits U.rank := by
  by_cases e : Fintype.card I = 0
  · simp [e]
  apply capLog14; intro n
  apply (Ordered.matrixSize U Z du dz cov n _ le_rfl (Nat.pos_of_ne_zero e)).trans
  apply Nat.mul_le_mul_right
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

end
end CrossChar
