import SixthSize
namespace MVSixth
open Finset Function Matrix
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The exponent of the family size is forced by the labelwise identical pairs. -/
theorem diagonalLower {P I G : Type*} [Fintype P] [Fintype I] [AddCommGroup G]
    (z : I→G) (U : I→I→Prop) (diag : ∀ i, U i i) :
    (Fintype.card I)^(Fintype.card P) ≤ marked (P:=P) z U := by
  classical
  let f (p : P→I) : {t : (P→I) × (P→I) // (∑ i,z (t.1 i))=(∑ i,z (t.2 i)) ∧ ∀ i,U (t.2 i) (t.1 i)} :=
    ⟨(p,p),rfl,fun i ↦ diag _⟩
  have bound := Fintype.card_le_of_injective f (fun p q e ↦ congrArg (fun x ↦ (Subtype.val x).1) e)
  simpa only [marked,Fintype.card_fun] using bound

theorem fourthLoss (h : ℕ) : loss (h^2) 2 = 2^22*h^56 := by
  norm_num [loss,Nat.choose]; ring

theorem fifthLoss (h : ℕ) : loss (h^2) 3 = 2^56*h^240 := by
  norm_num [loss,Nat.choose]; ring

theorem symmetricRankEnergy {I F D : Type*} [Fintype I] [Field F] [AddCommGroup D] [Fintype D]
    (S : Matrix I I F) (z : I→I→D) (ds : ∀ i, S i i≠0) (sym : ∀ i j, S i j≠0 → S j i≠0)
    (dz : ∀ i,z i i≠0) (cover : ∀ i j, i≠j → S i j≠0 → z i j=0)
    (n k : ℕ) (le : k≤2^n) (hi : 0<Fintype.card I) :
    energy (D:=Fin k) z ≤ loss S.rank n*(Fintype.card I)^k := by
  obtain ⟨x,y,f⟩ := MVFifth.rankFactors S
  simpa only [Fintype.card_fin] using arbitraryOrder S x y f ds sym z dz cover n k le hi

/-- A rank-sensitive energy bound for a directed flag matrix in its own field. -/
theorem rankMoment {I F D : Type*} [Fintype I] [Field F] [AddCommGroup D] [Fintype D]
    (U : Matrix I I F) (z : I→I→D) (du : ∀ i, U i i≠0) (dz : ∀ i,z i i≠0)
    (cover : ∀ i j, i≠j → U i j≠0 → z i j=0) (n k : ℕ) (le : k≤2^n) (hi : 0<Fintype.card I) :
    marked (P:=Fin k) z (fun i j ↦ U i j≠0) ≤ loss (U.rank^2) n*(Fintype.card I)^k := by
  obtain ⟨x,y,f⟩ := MVFifth.rankFactors U
  have h := (markedLe (P:=Fin k) z (fun i j ↦ U i j≠0)).trans
    (directed U x y f du z dz cover n k le hi)
  simpa only [Fintype.card_fin] using h

/-- Both alphabet choices for the rank-sensitive argument have size at most three. -/
theorem rankLog {I F D : Type*} [Fintype I] [Field F] [Field D] [Fintype D]
    (U : Matrix I I F) (B : Matrix I I D) (du : ∀ i, U i i≠0) (db : ∀ i,B i i=0)
    (cover : ∀ i j, i≠j → U i j≠0 → B i j=1) (alphabet : Fintype.card D≤3)
    (hi : 0<Fintype.card I) :
    let L := Nat.log 2 U.rank+1
    (Nat.log 2 (Fintype.card I))^2 ≤ 1024*max (B.rank+1) L*L := by
  apply optimized (Fintype.card I) B.rank U.rank _ (by omega) (Nat.lt_pow_succ_log_self (by decide) _).le
  intro n
  exact (rankSize U B du db cover n _ le_rfl hi).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left alphabet _))

#print axioms diagonalLower
#print axioms fourthLoss
#print axioms fifthLoss
#print axioms symmetricRankEnergy
#print axioms rankMoment
#print axioms rankLog
end
end MVSixth
