import SixthCanonical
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

/-- An explicit integer-log optimization of the finite moment inequality. -/
theorem optimized (K d h L : ℕ) (positive : 1≤L) (feature : h≤2^L)
    (cap : ∀ n : ℕ, K^(2^n) ≤ 3^d * loss (h^2) n) :
    (Nat.log 2 K)^2 ≤ 1024*max (d+1) L*L := by
  let D := max (d+1) L
  obtain ⟨n,fit,small⟩ := dyadicChoice D L positive (le_max_right _ _)
  let k : ℕ := 2^n
  have block : 2^(n+1)=2*k := by rw [pow_succ]; dsimp [k]; omega
  have dn : d≤k^2*L := (Nat.le_succ _).trans ((le_max_left _ _).trans fit)
  have cn : (2^(n+1)).choose 2 ≤ (2*k)^2 := by rw [block]; exact Nat.choose_le_pow _ _
  have hp : (h^2)^((2^(n+1)).choose 2) ≤ 2^(L*2*((2*k)^2)) := calc
    _ ≤ ((2^L)^2)^((2^(n+1)).choose 2) := Nat.pow_le_pow_left (Nat.pow_le_pow_left feature _) _
    _ = 2^(L*2*((2^(n+1)).choose 2)) := by rw [pow_mul,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ cn)
  have groups : 3^d≤2^(2*d) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  have overhead : 4^(n+1)=2^(2*(n+1)) := by rw [pow_mul]; norm_num
  have enc : (2^n)^(2^(n+1))=2^(n*(2*k)) := by rw [block]; exact (pow_mul 2 n (2*k)).symm
  have nk : n+1 ≤ k := n.lt_two_pow_self
  have kp : 1≤k := Nat.one_le_two_pow
  have e : 2*d + 2*(n+1) + L*2*(2*k)^2 + n*(2*k) ≤ 16*L*k*k := by
    have kd : k^2≤k^2*L := Nat.le_mul_of_pos_right _ positive
    have nd := Nat.mul_le_mul_right (2*k) (Nat.le_of_succ_le nk)
    nlinarith [Nat.mul_le_mul_left k kp]
  have bound : K^k≤(2^(16*L*k))^k := calc
    _ ≤ 3^d * loss (h^2) n := cap n
    _ ≤ 2^(2*d) * (4^(n+1)*2^(L*2*(2*k)^2)*(2^n)^(2^(n+1))) :=
      Nat.mul_le_mul groups (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp))
    _ = 2^(2*d+2*(n+1)+L*2*(2*k)^2+n*(2*k)) := by rw [overhead,enc]; simp only [pow_add]; ring
    _ ≤ 2^(16*L*k*k) := Nat.pow_le_pow_right (by decide) e
    _ = _ := pow_mul _ _ _
  have base : K ≤ 2^(16*L*k) := le_of_pow_le_pow_left₀ (by omega : k≠0) (Nat.zero_le _) bound
  have lg := Nat.log_mono_right (b:=2) base
  rw [Nat.log_pow (by decide)] at lg
  have sq := Nat.pow_le_pow_left lg 2
  change k^2*L ≤ 4*D at small
  change (Nat.log 2 K)^2 ≤ 1024*D*L
  calc _ ≤ (16*L*k)^2 := sq
       _ = 256*L*(k^2*L) := by ring
       _ ≤ 256*L*(4*D) := Nat.mul_le_mul_left _ small
       _ = _ := by ring

/-- The optimized bound includes empty families and dimension zero. -/
theorem canonicalLog {I : Type*} [Fintype I] (d : ℕ) (u v : I → Fin d → ZMod 6)
    (diag : ∀ i, inner6 u v i i=0)
    (off : ∀ i j, i≠j → inner6 u v i j=1 ∨ inner6 u v i j=3 ∨ inner6 u v i j=4) :
    (Nat.log 2 (Fintype.card I))^2 ≤ 1024*(d+1)*(Nat.log 2 (d+1)+1) := by
  by_cases empty : Fintype.card I=0
  · simp [empty]
  have hi := Nat.pos_of_ne_zero empty
  let L := Nat.log 2 (d+1)+1
  have feature := (Nat.lt_pow_succ_log_self (by decide : 1<2) (d+1)).le
  have lo : L≤d+1 := Nat.log_lt_self 2 (by omega : d+1≠0)
  have p := optimized (Fintype.card I) d (d+1) L (by dsimp [L]; omega) feature
    (fun n ↦ (canonical d u v diag off n (2^n) le_rfl hi).2.2.2)
  rwa [max_eq_left lo] at p

#print axioms optimized
#print axioms canonicalLog
end
end MVSixth
