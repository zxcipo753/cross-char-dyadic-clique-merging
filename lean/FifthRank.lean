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

open Matrix Function
noncomputable section
theorem rankFactors {I J F : Type*} [Fintype I] [Fintype J] [Field F]
    (M : Matrix I J F) :
    ∃ (x : I → Fin M.rank → F) (y : J → Fin M.rank → F), ∀ i j, M i j=∑ t, x i t*y j t := by
  classical
  obtain ⟨κ,f,hf,span,ind⟩ := exists_linearIndependent' F M.row
  let : Fintype κ := Fintype.ofInjective f hf
  have dim : Fintype.card κ = M.rank := by
    rw [M.rank_eq_finrank_span_row,← span]
    exact linearIndependent_iff_card_eq_finrank_span.mp ind
  let e := Fintype.equivFinOfCardEq dim
  have ex (i:I) : ∃ c : κ → F, ∑ a, c a • M.row (f a)=M.row i := by
    apply (Submodule.mem_span_range_iff_exists_fun F).mp
    change M.row i ∈ Submodule.span F (Set.range (M.row ∘ f))
    rw [span]
    exact Submodule.subset_span ⟨i,rfl⟩
  let c (i:I) := Classical.choose (ex i)
  refine ⟨fun i t ↦ c i (e.symm t), fun j t ↦ M (f (e.symm t)) j,?_⟩
  intro i j
  have val := congrFun (Classical.choose_spec (ex i)) j
  change M i j = ∑ t, c i (e.symm t)*M (f (e.symm t)) j
  rw [Equiv.sum_comp e.symm (fun a ↦ c i a*M (f a) j)]
  simpa only [c,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.row_apply] using val.symm

end
end MVFifth
