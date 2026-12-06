import SharpLog

namespace CrossChar
open MVSixth Matrix
noncomputable section
private theorem linearExponents (n : ℕ) : 2*n ≤ 2^n ∧ 3*n ≤ 2^n+2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases small : n<2
    · interval_cases n <;> decide
    · have h : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2≤n)
      obtain ⟨h2,h3⟩ := ih
      rw [pow_succ]
      omega

private theorem logTenCost (h n : ℕ) :
    (sharpLoss h n)^9 ≤ 2^(20*bits h*(2^n)^2) := by
  let t := 2^n
  let L := bits h
  let c := (2^(n+1)).choose 2
  have pos : 0<t := pow_pos (by decide) _
  have block : 2^(n+1)=2*t := by rw [pow_succ]; dsimp [t]; omega
  have ce : c+t=2*t^2 := by
    change (2^(n+1)).choose 2+t=_
    rw [block,Nat.choose_two_right, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have a : 2*t-1+1=2*t := by omega
    nlinarith only [congrArg (fun j : ℕ ↦ t*j) a]
  have idn : (sharpLoss h n)^9 = (h^9)^c * 2^(18*n*t) := by
    change (h^c*(2^n)^(2^(n+1)))^9 = _
    rw [block]
    simp only [mul_pow, ← pow_mul]
    congr 1 <;> congr 1 <;> ring
  have bound (B : ℕ) (hr : h^9 ≤ 2^B) (hb : B*c+18*n*t ≤ 20*L*t^2) :
      (sharpLoss h n)^9 ≤ 2^(20*L*t^2) := by
    rw [idn]
    calc _ ≤ (2^B)^c * 2^(18*n*t) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr _)
         _ = _ := by rw [← pow_mul,← pow_add]
         _ ≤ _ := Nat.pow_le_pow_right (by decide) hb
  have b := Nat.lt_pow_succ_log_self (by decide : 1<2) h
  change h<2^L at b
  have lpos : 0<L := Nat.succ_pos _
  obtain ⟨two,three⟩ := linearExponents n
  change 2*n≤t at two
  change 3*n≤t+2 at three
  by_cases one : L=1
  · have small : h≤1 := by rw [one] at b; omega
    apply bound 0 (by simpa using Nat.pow_le_pow_left small 9)
    rw [one]
    nlinarith only [Nat.mul_le_mul_right t two]
  by_cases eq2 : L=2
  · have small : h≤3 := by rw [eq2] at b; omega
    apply bound 15 ((Nat.pow_le_pow_left small 9).trans (by decide))
    rw [eq2]
    nlinarith only [Nat.mul_le_mul_right t two,ce,Nat.zero_le t,Nat.zero_le (t^2)]
  · refine bound (9*L) ?_ ?_
    · rw [Nat.mul_comm 9 L,pow_mul]
      exact Nat.pow_le_pow_left b.le _
    · have t3 : 3≤L := by omega
      have hc : 18*n ≤ (2*t+9)*L := by
        nlinarith only [three,Nat.mul_le_mul_left (2*t+9) t3]
      nlinarith only [Nat.mul_le_mul_right t hc,congrArg (fun j : ℕ ↦ L*j) ce]

/-- A sharper universal constant with the bit length of the flag width. -/
theorem capLog10 (K A h : ℕ) (cap : ∀ n, K^(2^n) ≤ 2^A*sharpLoss h n) :
    (Nat.log 2 K)^2 ≤ 10*max A (bits h)*bits h := by
  by_cases ez : K=0
  · simp [ez]
  let g := Nat.log 2 K
  let L := bits h
  have lp : 0<L := Nat.succ_pos _
  have low : 2^g ≤ K := Nat.pow_log_le_self 2 ez
  by_cases sm : 9*A≤40*L
  · have c := cap 0
    have small : K≤2^A*h := by simpa [sharpLoss] using c
    have gb : g≤A+L := by
      apply (pow_le_pow_iff_right₀ (by decide : 1<(2:ℕ))).mp
      rw [pow_add]
      exact (low.trans small).trans (Nat.mul_le_mul_left _ (lePowBits h))
    change g^2≤10*max A L*L
    nlinarith only [Nat.pow_le_pow_left gb 2,Nat.mul_le_mul_right A sm,
      Nat.mul_le_mul_right L (le_max_left A L), Nat.mul_le_mul_right L (le_max_right A L)]
  · obtain ⟨n,fit,small⟩ := dyadicChoice (9*A) (40*L) (by omega) (by omega)
    let t := 2^n
    let x := 40*L*t^2
    have lo : 9*A≤x := by simpa [x,t,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using fit
    have hi : x≤4*(9*A) := by simpa [x,t,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using small
    have gt : 9*g*t≤9*A+20*L*t^2 := by
      apply (pow_le_pow_iff_right₀ (by decide : 1<(2:ℕ))).mp
      calc 2^(9*g*t) = ((2^g)^t)^9 := by rw [← pow_mul,← pow_mul]; congr 1; ring
           _ ≤ (2^A*sharpLoss h n)^9 := Nat.pow_le_pow_left ((Nat.pow_le_pow_left low t).trans (cap n)) _
           _ ≤ _ := by
              rw [mul_pow,pow_add,←pow_mul,Nat.mul_comm A 9]
              exact Nat.mul_le_mul_left _ (logTenCost h n)
    have quad : (2*(9*A)+x)^2≤9*(9*A)*x := by
      zify at lo hi ⊢
      nlinarith [mul_nonneg (show 0≤(x:ℤ)-9*A by omega) (show 0≤4*(9*(A:ℤ))-x by omega)]
    have dbl : 18*g*t≤2*(9*A)+x := by dsimp [x]; nlinarith only [gt]
    have scaled := (Nat.pow_le_pow_left dbl 2).trans quad
    have target : g^2*t^2≤(10*A*L)*t^2 := by dsimp [x] at scaled; nlinarith only [scaled]
    change g^2≤10*max A L*L
    rw [max_eq_left (by omega : L≤A)]
    exact Nat.le_of_mul_le_mul_right target (pow_pos (by dsimp [t]; positivity) _)

theorem matrixLog10 {I F D : Type*} [Fintype I] [Field F] [Field D] [Fintype D]
    (U : Matrix I I F) (Z : Matrix I I D) (du : ∀ i, U i i ≠ 0) (dz : ∀ i, Z i i ≠ 0)
    (co : ∀ i j, i ≠ j → U i j ≠ 0 → Z i j = 0) :
    (Nat.log 2 (Fintype.card I))^2 ≤
      10*max (Nat.clog 2 ((Fintype.card D)^Z.rank)) (bits U.rank)*bits U.rank := by
  by_cases e : Fintype.card I = 0
  · simp [e]
  apply capLog10; intro n
  exact (Ordered.matrixSize U Z du dz co n _ le_rfl (Nat.pos_of_ne_zero e)).trans
    (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _))
end
end CrossChar
