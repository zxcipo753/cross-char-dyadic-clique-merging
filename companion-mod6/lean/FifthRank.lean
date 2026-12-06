import Fourth
import Mathlib

namespace MVFifth
open Finset
/-- A basis of rows must meet every nonzero column. -/
theorem sparseRows {E P F : Type*} [Fintype E] [Fintype P] [Field F] [DecidableEq F]
    (C : Matrix E P F) (live : ∀ j, ∃ i, C i j ≠ 0) (s : ℕ)
    (sparse : ∀ i, (univ.filter (fun j ↦ C i j ≠ 0)).card ≤ s) :
    Fintype.card P ≤ s*C.rank := by
  classical
  obtain ⟨κ,f,hf,span,ind⟩ := exists_linearIndependent' F C.row
  let : Fintype κ := Fintype.ofInjective f hf
  have dim : Fintype.card κ = C.rank := by
    rw [C.rank_eq_finrank_span_row,← span]
    exact linearIndependent_iff_card_eq_finrank_span.mp ind
  let supp (i : κ) := univ.filter (fun j ↦ C (f i) j ≠ 0)
  have hits (j : P) : ∃ i, C (f i) j ≠ 0 := by
    by_contra! zero
    obtain ⟨i, hi⟩ := live j
    have mem : C.row i ∈ Submodule.span F (Set.range (C.row ∘ f)) := by
      rw [span]
      exact Submodule.subset_span ⟨i,rfl⟩
    apply hi
    change C.row i j = 0
    apply Submodule.span_induction (p := fun w _ ↦ w j=0) _ _ _ _ mem
    · rintro w ⟨u,rfl⟩; exact zero u
    · rfl
    · intro v w _ _ hv hw; simp [hv,hw]
    · intro k w _ hw; simp [hw]
  have incl : (univ : Finset P) ⊆ univ.biUnion supp := by
    intro j _
    obtain ⟨i,hi⟩ := hits j
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  calc
    Fintype.card P ≤ (univ.biUnion supp).card := by simpa using card_le_card incl
    _ ≤ ∑ i : κ, (supp i).card := card_biUnion_le
    _ ≤ ∑ _ : κ, s := sum_le_sum (fun i _ ↦ sparse (f i))
    _ = s*C.rank := by simp [dim,Nat.mul_comm]

/-- Directed support bound for a nonzero diagonal.  No symmetry of the matrix is required. -/
theorem diagonalSupport {I F : Type*} [Fintype I] [Field F] [DecidableEq F]
    (U : Matrix I I F) (diag : ∀ i, U i i ≠ 0) :
    (Fintype.card I)^2 ≤ 4*U.rank*(∑ i, (univ.filter (fun j ↦ U i j ≠ 0)).card) := by
  classical
  let m := Fintype.card I
  let deg (i : I) := (univ.filter (fun j ↦ U i j ≠ 0)).card
  let e := ∑ i, deg i
  change m^2 ≤ 4*U.rank*e
  by_cases hm : m = 0
  · simp [hm]
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  let q := (2*e)/m
  let L := univ.filter (fun i ↦ deg i ≤ q)
  let H := univ.filter (fun i ↦ ¬deg i ≤ q)
  have split : H.card + L.card = m := by
    dsimp [H,L,m]; rw [add_comm, card_filter_add_card_filter_not, card_univ]
  have heav : H.card * (q+1) ≤ e := calc
    H.card * (q+1) = ∑ _i ∈ H, (q+1) := by simp
    _ ≤ ∑ i ∈ H, deg i := sum_le_sum (fun i hi ↦ by
      have ht : ¬deg i ≤ q := (mem_filter.mp hi).2; omega)
    _ ≤ ∑ i, deg i := sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
  have gap : 2*e < m*(q+1) := by
    have r := Nat.mod_lt (2*e) hmpos
    have l := Nat.mod_add_div (2*e) m
    dsimp [q]; rw [Nat.mul_add]; omega
  have half : m ≤ 2*L.card := by
    by_contra! hn
    have bh : m ≤ 2*H.card := by omega
    have k := Nat.mul_le_mul_right (q+1) bh
    nlinarith only [k,heav,gap]
  let C := U.submatrix (fun i : (L : Type _) ↦ i.val) (fun i : (L : Type _) ↦ i.val)
  have low : ∀ i, (univ.filter (fun j ↦ C i j ≠ 0)).card ≤ q := by
    intro i
    apply le_trans _ ((mem_filter.mp i.property).2 : deg i.val ≤ q)
    apply card_le_card_of_injOn (fun j : (L : Type _) ↦ j.val)
    · intro j hj; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
    · exact Subtype.val_injective.injOn
  have cap := sparseRows C (fun j ↦ ⟨j, diag j.val⟩) q low
  rw [Fintype.card_coe] at cap
  have cap' := cap.trans (Nat.mul_le_mul_left q (U.rank_submatrix_le _ _))
  have qbound : q*m ≤ 2*e := Nat.div_mul_le_self _ _
  calc
    m^2 ≤ (2*(q*U.rank))*m := by
      rw [sq]; exact Nat.mul_le_mul_right m (half.trans (Nat.mul_le_mul_left 2 cap'))
    _ = 2*U.rank*(q*m) := by ring
    _ ≤ 2*U.rank*(2*e) := Nat.mul_le_mul_left _ qbound
    _ = _ := by ring

/-- Three binary linear tests in a common column feature space have cubic rank at most. -/
theorem cubicTests {I J T F : Type*} [Fintype I] [Fintype J] [Fintype T] [Field F]
    (a b c : I → T → F) (w : J → T → F) :
    (Matrix.of fun i j ↦ (∑ t, a i t*w j t)*(∑ t, b i t*w j t)*(∑ t, c i t*w j t)).rank
      ≤ (Fintype.card T)^3 := by
  classical
  let X : Matrix I (T × T × T) F := fun i t ↦ a i t.2.2*b i t.2.1*c i t.1
  let Y : Matrix (T × T × T) J F := fun t j ↦ w j t.1*w j t.2.1*w j t.2.2
  have eqn : (Matrix.of fun i j ↦ (∑ t, a i t*w j t)*(∑ t, b i t*w j t)*(∑ t, c i t*w j t))
      = X*Y := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, X, Y, Fintype.sum_prod_type, Finset.sum_mul,
      Finset.mul_sum]
    apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro y _
    apply sum_congr rfl; intro z _
    ring
  rw [eqn]
  apply (Matrix.rank_mul_le_left _ _).trans
  simpa [pow_succ,Nat.mul_assoc] using X.rank_le_card_width

#print axioms sparseRows
#print axioms diagonalSupport
#print axioms cubicTests
end MVFifth
