import PrimeVectors

namespace CrossChar
open Finset Matrix MVSixth
noncomputable section

theorem affineFlagRank {I F : Type*} [Fintype I] [Field F] {d : ℕ}
    (u v : I → Fin d → F) (a : I → F) :
    (Matrix.of fun i j ↦ a j-inner u v i j).rank ≤ d+1 := by
  let x (i : I) : Option (Fin d) → F := Option.elim' 1 (fun l ↦ -u i l)
  let y (j : I) : Option (Fin d) → F := Option.elim' (a j) (v j)
  have rk := rankOfFeatures (Matrix.of fun i j ↦ a j-inner u v i j) x y (by
    intro i j
    rw [Fintype.sum_option]
    simp only [Matrix.of_apply,x,y,Option.elim',one_mul,neg_mul,sum_neg_distrib,inner,sub_eq_add_neg])
  simpa using rk

/-- A union of two column-dependent affine hyperplanes, in different fields. -/
theorem linearCoverSize {I F D : Type*} [Fintype I] [Field F] [Field D] [Fintype D] {d b : ℕ}
    (u v : I → Fin d → F) (w y : I → Fin b → D) (a : I → F) (c : I → D)
    (ha : ∀ i, a i ≠ inner u v i i) (hc : ∀ i, c i ≠ inner w y i i)
    (co : ∀ i j, i ≠ j → inner u v i j = a j ∨ inner w y i j = c j)
    (n k : ℕ) (hk : k ≤ 2^n) (pos : 0 < Fintype.card I) :
    Fintype.card I^k ≤ (Fintype.card D)^b * sharpLoss (d+1) n := by
  let U := Matrix.of fun i j ↦ a j-inner u v i j
  let z (i j : I) := c j-inner w y i j
  have cv (i j : I) (ne : i ≠ j) (nz : U i j ≠ 0) : z i j=0 := by
    rcases co i j ne with h|h
    · exact (nz (sub_eq_zero.mpr h.symm)).elim
    · exact sub_eq_zero.mpr h.symm
  have cap := orderedAffineSize U w (dotHom y) c z (fun _ ↦ rfl)
    (fun i ↦ sub_ne_zero.mpr (ha i)) (fun i ↦ sub_ne_zero.mpr (hc i)) cv n k hk pos
  simpa using cap.trans (Nat.mul_le_mul_left _ (sharpLossMono (affineFlagRank u v a) n))

/-- The CRT cross, including the three canonical nonzero bit patterns. -/
theorem crtCrossLog {I : Type*} [Fintype I] {m p q d : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ∣ m) (hq : q ∣ m) (u v : I → Fin d → ZMod m)
    (a : I → ZMod p) (c : I → ZMod q)
    (ha : ∀ i, a i ≠ reduce hp (inner u v i i)) (hc : ∀ i, c i ≠ reduce hq (inner u v i i))
    (co : ∀ i j, i ≠ j → reduce hp (inner u v i j)=a j ∨ reduce hq (inner u v i j)=c j) :
    (Nat.log 2 (Fintype.card I))^2 ≤ 10*max (Nat.clog 2 q*d) (bits (d+1))*bits (d+1) := by
  by_cases e : Fintype.card I = 0
  · simp [e]
  let x (i : I) (l : Fin d) := reduce hp (u i l)
  let y (i : I) (l : Fin d) := reduce hp (v i l)
  let w (i : I) (l : Fin d) := reduce hq (u i l)
  let b (i : I) (l : Fin d) := reduce hq (v i l)
  have xp (i j : I) : inner x y i j=reduce hp (inner u v i j) := by simp only [inner,x,y,map_sum,map_mul]
  have wq (i j : I) : inner w b i j=reduce hq (inner u v i j) := by simp only [inner,w,b,map_sum,map_mul]
  apply capLog10; intro n
  have bound := linearCoverSize x y w b a c (by simpa only [xp] using ha)
    (by simpa only [wq] using hc) (by simpa only [xp,wq] using co) n _ le_rfl (Nat.pos_of_ne_zero e)
  rw [ZMod.card] at bound
  apply bound.trans (Nat.mul_le_mul_right _ ?_)
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
end
end CrossChar
