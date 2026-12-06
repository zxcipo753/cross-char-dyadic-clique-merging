import SixthConsequences
namespace MVSixth
open Matrix Finset MVFifth
noncomputable section

theorem affineRank {I F : Type*} [Fintype I] [Field F] (M : Matrix I I F) :
    (Matrix.of fun i j ↦ 1-M i j).rank≤M.rank+1 := by
  classical
  obtain ⟨x,y,h⟩ := rankFactors M
  let X : Matrix I (Option (Fin M.rank)) F := fun i ↦ Option.elim' 1 (fun t ↦ -x i t)
  let Y : Matrix (Option (Fin M.rank)) I F := fun t j ↦ Option.elim' 1 (y j) t
  have eqn : (Matrix.of fun i j ↦ 1-M i j)=X*Y := by
    ext i j
    rw [Matrix.mul_apply]
    simp [X,Y,h,Fintype.sum_option,sub_eq_add_neg]
  rw [eqn]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using X.rank_le_card_width)

theorem reverseCover : ∀ t : ZMod 6, (t=1 ∨ t=3 ∨ t=4) → 1-red3 t≠0 → red2 t=1 := by decide

/-- The two rank-sensitive size bounds refer to the same raw table. -/
theorem bothRanks {I : Type*} [Fintype I] (d : ℕ) (u v : I → Fin d → ZMod 6)
    (diag : ∀ i, inner6 u v i i=0)
    (off : ∀ i j, i≠j → inner6 u v i j=1 ∨ inner6 u v i j=3 ∨ inner6 u v i j=4)
    (n k : ℕ) (le : k≤2^n) (hi : 0<Fintype.card I) :
    let A := Matrix.of fun i j ↦ red2 (inner6 u v i j)
    let B := Matrix.of fun i j ↦ red3 (inner6 u v i j)
    (Fintype.card I)^k ≤ min (3^B.rank * loss ((A.rank+1)^2) n)
                              (2^A.rank * loss ((B.rank+1)^2) n) := by
  classical
  let A := Matrix.of fun i j ↦ red2 (inner6 u v i j)
  let B := Matrix.of fun i j ↦ red3 (inner6 u v i j)
  let U := Matrix.of fun i j ↦ 1-A i j
  let V := Matrix.of fun i j ↦ 1-B i j
  have plus (x : B₂) : 1-x=1+x := by revert x; decide
  have l := rankSize U B (fun i ↦ by simp [U,A,diag]) (fun i ↦ by simp [B,diag])
    (fun i j ne h ↦ by
      have hh : 1+red2 (inner6 u v i j)≠0 := by simpa only [U,A,Matrix.of_apply,plus] using h
      exact (sub_eq_zero.mp (residueCover _ (off i j ne) hh)).symm) n k le hi
  have r := rankSize V A (fun i ↦ by simp [V,B,diag]) (fun i ↦ by simp [A,diag])
    (fun i j ne h ↦ reverseCover _ (off i j ne) h) n k le hi
  simp only [ZMod.card] at l r
  have m (q s : ℕ) (leq : q ≤ s) : loss (q^2) n≤loss (s^2) n := by
    unfold loss; gcongr
  exact le_min (l.trans (Nat.mul_le_mul_left _ (m _ _ (affineRank A))))
               (r.trans (Nat.mul_le_mul_left _ (m _ _ (affineRank B))))

#print axioms affineRank
#print axioms bothRanks
end
end MVSixth
