import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Tactic

open Finset
namespace MVFourth

/-- An invertible sum-by-rows admits an invertible transversal of row summands. -/
theorem independentSelection {I T F : Type*} [Fintype I] [DecidableEq I] [Fintype T]
    [Field F] (rows : I → T → I → F)
    (h : Matrix.det (fun i ↦ ∑ t, rows i t) ≠ 0) :
    ∃ pick : I → T, LinearIndependent F (fun i ↦ rows i (pick i)) := by
  classical
  let D := (Matrix.detRowAlternating : (I → F) [⋀^I]→ₗ[F] F).toMultilinearMap
  have ex := D.map_sum rows
  have hn : D (fun i ↦ ∑ t, rows i t) ≠ 0 := h
  rw [ex] at hn
  by_contra! bad
  apply hn
  apply Finset.sum_eq_zero
  intro p _
  exact Matrix.det_eq_zero_of_not_linearIndependent_rows (bad p)

/-- The determinant selection gives a partition of the unmasked rows.
The Boolean coefficients allow this statement over any field and in
particular for a binary rank factorization of the CRT zero test. -/
theorem maskPartition {I T F : Type*} [Fintype I] [DecidableEq I] [Fintype T]
    [Field F] (V : I → I → F) (useRow : I → T → Bool) (mask : T → I → F)
    (unit : ∀ i j, (∑ t, if useRow i t then mask t j * V i j else 0)
       = (1 : Matrix I I F) i j) :
    ∃ pick : I → T, ∀ t : T, LinearIndependent F (fun i : {i : I // pick i=t} ↦ V i.val) := by
  classical
  let row (i : I) (t : T) : I → F := fun j ↦ if useRow i t then mask t j * V i j else 0
  have matrixOne : (fun i ↦ ∑ t, row i t) = (1 : Matrix I I F) := by
    ext i j
    simpa only [Finset.sum_apply, row] using unit i j
  obtain ⟨pick,ind⟩ := independentSelection row (by rw [matrixOne, Matrix.det_one]; exact one_ne_zero)
  have active (i : I) : useRow i (pick i) = true := by
    by_contra no
    apply ind.ne_zero i
    funext j
    simp [row, no]
  refine ⟨pick, fun t ↦ ?_⟩
  let f : (I → F) →ₗ[F] (I → F) :=
    { toFun := fun v j ↦ mask t j * v j
      map_add' := fun v w ↦ by funext j; simp [mul_add]
      map_smul' := fun c v ↦ by funext j; simp [Pi.smul_apply, mul_left_comm] }
  apply LinearIndependent.of_comp f
  have h := ind.comp (fun i : {i : I // pick i=t} ↦ i.val) Subtype.val_injective
  convert h using 1
  funext i j
  change mask t j * V i.val j = row i.val (pick i.val) j
  have ai : useRow i.val t = true := by simpa only [i.property] using active i.val
  simp [row, i.property, ai]

#print axioms maskPartition

/-- A linear relation on the pivot variables is determined by the remaining bits. -/
theorem pivotInjective {I V F : Type*} [Fintype I] [Field F] [AddCommGroup V]
    [Module F V] (u : I → V) (hu : LinearIndependent F u) (a b : I → F)
    (h : ∑ i, a i • u i = ∑ i, b i • u i) : a = b := by
  classical
  apply funext
  intro i
  have hz : ∑ i, (a i - b i) • u i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  have e := (Fintype.linearIndependent_iff.mp hu) (fun i ↦ a i - b i) hz i
  exact sub_eq_zero.mp e

/-- For Boolean bits, the decoder tests the two unmarked positive bits and the
marked negative bit. The additional ordinary class is the marked (first,first) class. -/
def tripleDecoder (b c x : Bool) : Bool := (b == c) && !(c == x)
theorem decodeDirection : ∀ a b c x y z : Bool,
    (a.toNat + b.toNat + c.toNat) % 3 = (x.toNat + y.toNat + z.toNat) % 3 →
    (tripleDecoder b c x = true ↔
       ((a = b ∧ b = c ∧ x = y ∧ y = z ∧ c ≠ x) ∨
        (a = x ∧ b = c ∧ c = y ∧ y = z ∧ a ≠ b))) := by decide

theorem xorDetectsWrap : ∀ a b c x y z : Bool,
    (a.toNat + b.toNat + c.toNat) % 3 = (x.toNat + y.toNat + z.toNat) % 3 →
    (((a ^^ b ^^ c ^^ x ^^ y ^^ z) = true) ↔
         (a = b ∧ b = c ∧ x = y ∧ y = z ∧ c ≠ x)) := by decide

/-- CRT signs for the translated positive and negative exceptions. -/
theorem translatedPredictor : ∀ z : ZMod 3,
    (1 + (z+1)^2 : ZMod 3) = (if z=2 then 1 else 2) ∧
    (1 + (z-1)^2 : ZMod 3) = (if z=1 then 1 else 2) := by decide

/-- The prescribed diagonal and the complementary bit table agree as matrices. -/
theorem correctedComplement : ∀ a diag : Bool, diag = true → a = false →
    ((1:ZMod 3) - 2*(a.toNat:ZMod 3) + (diag.toNat:ZMod 3)) =
      2 - (((!diag && !a).toNat):ZMod 3) := by decide
theorem correctedOffDiagonal : ∀ a : Bool,
    ((1:ZMod 3) - 2*(a.toNat:ZMod 3)) = 2 - ((!a).toNat:ZMod 3) := by decide

/-- A completely shattered coordinate set gives an identity minor on any
injectively indexed layer of equal-weight monomials. -/
theorem shatterRank {C I J L F : Type*} [DecidableEq C] [Fintype I] [DecidableEq I]
    [Fintype J] [Fintype L] [Field F] (tests : J → Finset C) (words : L → Finset C)
    (T : Finset C) (u : I → J) (v : I → L) (s : ℕ)
    (weight : ∀ i, (tests (u i)).card = s)
    (inj : Function.Injective fun i ↦ tests (u i))
    (trace : ∀ i, words (v i) ∩ T = tests (u i)) :
    Fintype.card I ≤ (Matrix.of fun j l ↦ (if tests j ⊆ words l then (1:F) else 0)).rank := by
  classical
  let M := Matrix.of fun j l ↦ (if tests j ⊆ words l then (1:F) else 0)
  have own (i : I) : tests (u i) ⊆ T := by rw [← trace]; exact inter_subset_right
  have val (i j : I) : tests (u i) ⊆ words (v j) ↔ i = j := by
    constructor
    · intro h
      apply inj
      change tests (u i) = tests (u j)
      apply Finset.eq_of_subset_of_card_le
      · rw [← trace j]
        exact subset_inter h (own i)
      · simp [weight]
    · rintro rfl
      rw [← trace]
      exact inter_subset_left
  have one : M.submatrix u v = 1 := by
    ext i j
    simp only [M, Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply, val]
  have h := Matrix.rank_submatrix_le M u v
  simpa only [one, Matrix.rank_one] using h

theorem sauerBound {C : Type*} [DecidableEq C] [Fintype C] (S : Finset (Finset C)) :
    S.card ≤ ∑ j ∈ Iic S.vcDim, (Fintype.card C).choose j :=
  S.card_le_card_shatterer.trans S.card_shatterer_le_sum_vcDim

/-- All rows are feature evaluations. The vanishing products give the
totally isotropic subspace used before applying the shattering bound. -/
theorem featureHalf {I J F : Type*} [Fintype I] [Fintype J] [DecidableEq I] [Field F]
    (T : Matrix J I F) (sign : I → F) (nonzero : ∀ i, sign i ≠ 0)
    (mom : ∀ u v, ∑ i, (T u i * sign i) * T v i = 0) :
    2*T.rank ≤ Fintype.card I := by
  classical
  let D := Matrix.diagonal sign
  have unit : D.det ≠ 0 := by simpa [D, Matrix.det_diagonal] using Finset.prod_ne_zero_iff.mpr (fun i _ ↦ nonzero i)
  have zero : (T*D)*T.transpose = 0 := by
    ext u v
    rw [Matrix.mul_apply]
    simpa only [D, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.zero_apply] using mom u v
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero zero
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero _ _ unit, Matrix.rank_transpose] at h
  omega

/-- Every coefficient below a prime-power period survives a shift of the
upper argument by that period. This proves the modular binomial step for
both the two-period layer incidence and its local disjointness inverse. -/
theorem chooseShift (p e z k : ℕ) (prime : p.Prime) (hk : k < p^e) :
    (((p^e+z).choose k : ℕ) : ZMod p) = (z.choose k : ZMod p) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j hj hn
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hv : ((p^e).choose j : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (prime.dvd_choose_pow hn (by omega))
    simp [hv]
  · simp

theorem repeatedChooseShift (p e m z k : ℕ) (prime : p.Prime) (hk : k < p^e) :
    (((p^e*m+z).choose k : ℕ) : ZMod p) = (z.choose k : ZMod p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, show p^e*m+p^e+z = p^e+(p^e*m+z) by omega,
      chooseShift p e _ k prime hk, ih]

/-- The intersection entry of the squared local disjointness matrix is
the identity bit. Here the layer weight is congruent to the top digit. -/
theorem disjointSquareEntry (p e m r j : ℕ) (prime : p.Prime)
    (hr : r < p^e) (hj : j ≤ r) :
    (((p^e*m+j).choose r : ℕ) : ZMod p) = (if j=r then 1 else 0) := by
  rw [repeatedChooseShift p e m j r prime hr]
  split_ifs with h
  · simp [h]
  · simp [Nat.choose_eq_zero_of_lt (show j<r by omega)]

/-- The full entry of the local disjointness matrix squared, with its
intermediate subsets summed. Equal-size sets of size r fit in a ground set
of size p^e*m+2*r. -/
theorem disjointLocalInverse {C : Type*} [DecidableEq C] (U R Q : Finset C)
    (p e m r : ℕ) (prime : p.Prime) (hr : r < p^e)
    (ur : R ⊆ U) (uq : Q ⊆ U) (cr : R.card=r) (cq : Q.card=r)
    (cu : U.card=p^e*m+2*r) :
    (∑ T ∈ U.powersetCard r, if Disjoint R T ∧ Disjoint T Q then (1:ZMod p) else 0)
     = (if R=Q then 1 else 0) := by
  classical
  have ff : (U.powersetCard r).filter (fun T ↦ Disjoint R T ∧ Disjoint T Q) =
      (U \ (R ∪ Q)).powersetCard r := by
    ext T
    simp only [mem_filter, mem_powersetCard, Finset.disjoint_left, Finset.subset_iff,
      mem_sdiff, mem_union]
    grind
  have cardpart : (U \ (R ∪ Q)).card = p^e*m + (R ∩ Q).card := by
    rw [card_sdiff_of_subset (union_subset ur uq)]
    have h := card_union_add_card_inter R Q
    omega
  have small : (R ∩ Q).card ≤ r := (card_le_card inter_subset_left).trans_eq cr
  have same : (R ∩ Q).card = r ↔ R=Q := by
    constructor
    · intro hi
      have left : R ∩ Q = R := eq_of_subset_of_card_le inter_subset_left (by omega)
      have right : R ∩ Q = Q := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact left.symm.trans right
    · rintro rfl
      simpa using cr
  rw [← sum_filter, sum_const, nsmul_one, ff, card_powersetCard, cardpart,
    disjointSquareEntry p e m r _ prime hr small]
  simp only [same]

#print axioms disjointLocalInverse

/-- The two signed products give a nonzero entry precisely when a diagonal
flip occurs on one of the two sides. -/
theorem splitEntry : ∀ (v : ZMod 3) (l r : Bool), v ≠ 0 →
    (((if l then -v else v) - (if r then -v else v) ≠ 0) ↔ l ≠ r) := by
  decide

#print axioms chooseShift
#print axioms repeatedChooseShift
#print axioms disjointSquareEntry
#print axioms splitEntry
/-- Any balanced six-bit pattern is a wrap iff two bits on either
side are constant and the two sides differ. -/
theorem fourDetect : ∀ a b c x y z : Bool,
    (a.toNat+b.toNat+c.toNat)%3 = (x.toNat+y.toNat+z.toNat)%3 →
    ((a=b ∧ x=y ∧ a≠x) ↔ (a=b ∧ b=c ∧ x=y ∧ y=z ∧ a≠x)) := by decide

#print axioms fourDetect
#print axioms featureHalf
#print axioms shatterRank
#print axioms sauerBound
#print axioms independentSelection
#print axioms pivotInjective
#print axioms decodeDirection
#print axioms xorDetectsWrap
#print axioms translatedPredictor
#print axioms correctedComplement
#print axioms correctedOffDiagonal
end MVFourth
