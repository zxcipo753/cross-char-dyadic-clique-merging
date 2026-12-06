import BoxFeatures
import PrimeVectors

namespace CrossChar
open Finset Matrix Polynomial MVSixth
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A carry-sensitive flag on unrestricted integer coordinates, with no Boolean expansion. -/
theorem boxFlagRank {I : Type*} [Fintype I] {p d : ℕ} [Fact p.Prime]
    (e : ℕ) (r : I → ℕ) (u v : I → Fin d → ℕ) :
    (Matrix.of fun i j ↦ binFlag p e (r j) (inner u v i j)).rank ≤ (d+(p^e-1)).choose d := by
  let h := p^e-1
  let P (j : I) : (ZMod p)[X] := (X+1)^(offset (p^e) (r j)+h)
  rw [← budgetCard]
  apply rankOfFeatures _ (fun i ↦ colFeature (F:=ZMod p) d h (u i))
    (fun j ↦ rowFeature d h (v j) (P j))
  intro i j
  have ex := boxExpansion d h (v j) (u i) (P j)
  have sw : (∑ l, v j l * u i l) = inner u v i j := by simp only [inner,Nat.mul_comm]
  rw [sw] at ex
  dsimp only [P] at ex
  rw [← pow_add,coeff_X_add_one_pow] at ex
  change ((inner u v i j + offset (p^e) (r j)+h).choose h : ZMod p) = _
  rw [show inner u v i j+offset (p^e) (r j)+h = (offset (p^e) (r j)+h)+inner u v i j by omega, ex]
  exact sum_congr rfl (fun t _ ↦ mul_comm _ _)

/-- Any affine test on the other prime component can be used against a prime-power flag. -/
theorem primePowerFibreSize {I : Type*} [Fintype I] {p q d : ℕ} [Fact p.Prime] [Fact q.Prime]
    (e : ℕ) (u v : I → Fin d → ℕ) (r : I → ℕ) (c : I → ZMod q)
    (dp : ∀ i, (↑(inner u v i i : ℕ) : ZMod (p^e)) = r i)
    (dq : ∀ i, c i ≠ (↑(inner u v i i : ℕ) : ZMod q))
    (off : ∀ i j, i ≠ j → (↑(inner u v i j : ℕ) : ZMod (p^e)) = r j → (↑(inner u v i j : ℕ) : ZMod q) = c j)
    (a k : ℕ) (hk : k ≤ 2^a) (pos : 0 < Fintype.card I) :
    Fintype.card I^k ≤ q^d * sharpLoss ((d+(p^e-1)).choose d) a := by
  let U := Matrix.of fun i j ↦ binFlag p e (r j) (inner u v i j)
  let z (i j : I) := c j - (↑(inner u v i j : ℕ) : ZMod q)
  have du (i : I) : U i i ≠ 0 := by simp [U,lucasIndicator,dp]
  have dz (i : I) : z i i ≠ 0 := sub_ne_zero.mpr (dq i)
  have cv (i j : I) (ne : i ≠ j) (live : U i j ≠ 0) : z i j = 0 := by
    have eqn : (↑(inner u v i j : ℕ) : ZMod (p^e)) = r j := by
      by_contra neq; exact live (by simp [U,lucasIndicator,neq])
    exact sub_eq_zero.mpr (off i j ne eqn).symm
  have sz := orderedAffineSize U (fun i l ↦ (u i l : ZMod q))
    (dotHom (fun j l ↦ (v j l : ZMod q))) c z (by intro i; funext j; simp [z,inner,dotHom])
    du dz cv a k hk pos
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card] at sz
  exact sz.trans (Nat.mul_le_mul_left _ (sharpLossMono (boxFlagRank e r u v) a))

theorem twoPrimePowerSize {I : Type*} [Fintype I] {p d : ℕ} [Fact p.Prime] (odd : p ≠ 2)
    (e : ℕ) (u v : I → Fin d → ZMod (2*p^e)) (diag : ∀ i, inner u v i i = 0)
    (off : ∀ i j, i ≠ j → inner u v i j ≠ 0)
    (a k : ℕ) (hk : k ≤ 2^a) (pos : 0 < Fintype.card I) :
    Fintype.card I^k ≤ 2^d * sharpLoss ((d+(p^e-1)).choose d) a := by
  let x (i : I) (l : Fin d) := (u i l).val
  let y (i : I) (l : Fin d) := (v i l).val
  have ev (i j : I) : (↑(inner x y i j : ℕ) : ZMod (2*p^e)) = inner u v i j := by simp [inner,x,y]
  have cop : Nat.Coprime 2 (p^e) :=
    ((Nat.coprime_primes Nat.prime_two (Fact.out : p.Prime)).mpr (Ne.symm odd)).pow_right _
  have dd (i : I) : 2*p^e ∣ inner x y i i := (ZMod.natCast_eq_zero_iff ..).mp ((ev i i).trans (diag i))
  apply primePowerFibreSize e x y (fun _ ↦ 0) (fun _ ↦ 1) _ _ _ a k hk pos
  · intro i; rw [Nat.cast_zero,ZMod.natCast_eq_zero_iff]
    exact (dvd_mul_left (p^e) 2).trans (dd i)
  · intro i
    have h := (ZMod.natCast_eq_zero_iff _ 2).mpr ((dvd_mul_right 2 (p^e)).trans (dd i))
    rw [h]; exact one_ne_zero
  · intro i j ne eqp
    rw [Nat.cast_zero, ZMod.natCast_eq_zero_iff] at eqp
    have nz : (↑(inner x y i j : ℕ) : ZMod 2) ≠ 0 := by
      intro z
      have div := cop.mul_dvd_of_dvd_of_dvd ((ZMod.natCast_eq_zero_iff ..).mp z) eqp
      exact off i j ne ((ev i j).symm.trans ((ZMod.natCast_eq_zero_iff ..).mpr div))
    exact (show ∀ t : ZMod 2, t ≠ 0 → t = 1 by decide) _ nz

theorem twoPrimePowerLog {I : Type*} [Fintype I] {p d : ℕ} [Fact p.Prime] (odd : p ≠ 2)
    (e : ℕ) (u v : I → Fin d → ZMod (2*p^e)) (diag : ∀ i, inner u v i i = 0)
    (off : ∀ i j, i ≠ j → inner u v i j ≠ 0) :
    (Nat.log 2 (Fintype.card I))^2 ≤
      14 * max d (bits ((d+(p^e-1)).choose d)) * bits ((d+(p^e-1)).choose d) := by
  by_cases z : Fintype.card I = 0
  · simp [z]
  exact capLog14 _ _ _ (fun a ↦ twoPrimePowerSize odd e u v diag off a _ le_rfl (Nat.pos_of_ne_zero z))

end
end CrossChar
