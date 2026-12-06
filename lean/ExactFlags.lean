import SetSystems

namespace CrossChar
open Finset Matrix Function
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The incidence matrix on any collection of distinct subsets has determinant one. -/
theorem incidenceDet {I α F : Type*} [Fintype I] [DecidableEq I] [DecidableEq α] [Field F]
    (f : I → Finset α) (hf : Injective f) :
    (Matrix.of fun i j ↦ inc (F:=F) (f i) (f j)).det = 1 := by
  classical
  let V := Matrix.of fun i j ↦ inc (F:=F) (f i) (f j)
  let b (i : I) := (f i).card
  have tri : V.transpose.BlockTriangular b := by
    intro i j lt
    exact ite_eq_right (fun incl ↦ (not_le_of_gt lt) (Finset.card_le_card incl))
  have block (k : ℕ) : V.transpose.toSquareBlock b k = 1 := by
    ext i j
    change inc (F:=F) (f j.val) (f i.val) = _
    by_cases eqn : i=j
    · subst j; simp [inc]
    · have ne : ¬ f i.val ⊆ f j.val := by
        intro incl
        have eqc : (f j.val).card ≤ (f i.val).card := le_of_eq (j.property.trans i.property.symm)
        exact eqn (Subtype.ext (hf (Finset.eq_of_subset_of_card_le incl eqc)))
      simp [inc,ne,eqn]
  change V.det=1
  rw [← Matrix.det_transpose,tri.det]
  simp [block]

def layerSet {α : Type*} [Fintype α] {h : ℕ} (t : Layers α h) : Finset α := t.2.val

theorem layerSetInj {α : Type*} [Fintype α] {h : ℕ} : Injective (@layerSet α _ h) := by
  rintro ⟨⟨a,ha⟩,⟨A,hA⟩⟩ ⟨⟨b,hb⟩,⟨B,hB⟩⟩ same
  change A=B at same; subst B
  have ea := (Finset.mem_powersetCard.mp hA).2
  have eb := (Finset.mem_powersetCard.mp hB).2
  obtain rfl : a=b := ea.symm.trans eb
  rfl

/-- The exact rank on the degrees through h, for an arbitrary shift. -/
theorem shiftedLayerRank {α F : Type*} [Fintype α] [DecidableEq α] [Field F] (c h : ℕ) :
    (Matrix.of fun i j : Layers α h ↦
      (((layerSet i ∩ layerSet j).card+c).choose h : F)).rank =
      Fintype.card {t : Layers α h // (↑(c.choose (h-t.1.val)) : F) ≠ 0} := by
  classical
  let V := Matrix.of fun i j : Layers α h ↦ inc (F:=F) (layerSet i) (layerSet j)
  let w (t : Layers α h) : F := c.choose (h-t.1.val)
  have v : IsUnit V.det := by
    rw [show V.det=1 from incidenceDet (F:=F) (@layerSet α _ h) layerSetInj]
    exact isUnit_one
  have vt : IsUnit V.transpose.det := by rwa [Matrix.det_transpose]
  have eqn : (Matrix.of fun i j : Layers α h ↦
      (((layerSet i ∩ layerSet j).card+c).choose h : F)) = (V*Matrix.diagonal w)*V.transpose := by
    ext i j
    rw [Matrix.of_apply,vandermondeFeatures,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro t _
    simp only [Matrix.mul_diagonal,Matrix.transpose_apply,V,Matrix.of_apply,w,layerSet]
    ring
  rw [eqn,Matrix.rank_mul_eq_left_of_isUnit_det _ _ vt,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ v,Matrix.rank_diagonal]

theorem topChooseNonzero {p : ℕ} [Fact p.Prime] (e k : ℕ) (le : k ≤ p^e-1) :
    (↑((p^e-1).choose k) : ZMod p) ≠ 0 := by
  have pos : 0 < p^e := pow_pos (Fact.out : p.Prime).pos _
  induction k with
  | zero => simp
  | succ k ih =>
    have z := (ZMod.natCast_eq_zero_iff _ p).2
      (Nat.Prime.dvd_choose_pow (Fact.out : p.Prime) (Nat.succ_ne_zero k) (by omega : k+1 ≠ p^e))
    have eqn := Nat.choose_succ_succ (p^e-1) k
    rw [show (p^e-1).succ=p^e by omega] at eqn
    rw [eqn,Nat.cast_add] at z
    intro bad
    rw [bad,add_zero] at z
    exact ih (by omega) z

/-- The uniform Vandermonde feature bound is attained on the complete Boolean cube at residue zero. -/
theorem fullBooleanRank {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ} [Fact p.Prime] (e : ℕ) :
    (Matrix.of fun A B : Finset α ↦ binFlag p e 0 (A ∩ B).card).rank =
      setWidth (Fintype.card α) (p^e-1) := by
  classical
  let h := p^e-1
  let U := Matrix.of fun A B : Finset α ↦ binFlag p e 0 (A ∩ B).card
  apply le_antisymm (setFlagRank e (fun _ ↦ 0) id id)
  have eqn := shiftedLayerRank (α:=α) (F:=ZMod p) h h
  have allnz (t : Layers α h) : (↑(h.choose (h-t.1.val)) : ZMod p) ≠ 0 :=
    topChooseNonzero e _ (Nat.sub_le _ _)
  have card := Fintype.card_congr (Equiv.subtypeUnivEquiv allnz)
  have layer := layerCard α h
  simp only [← Nat.card_eq_fintype_card] at card eqn
  rw [← Nat.card_eq_fintype_card (α:=Layers α h)] at layer
  have eqn2 := eqn.trans (card.trans layer)
  have lower := Matrix.rank_submatrix_le U (@layerSet α _ h) (@layerSet α _ h)
  change (of fun i j : Layers α h ↦ binFlag p e 0 (layerSet i ∩ layerSet j).card).rank ≤ _ at lower
  simpa [binFlag,offset,h] using eqn2.ge.trans (by simpa [U,binFlag,offset,h] using lower)

end
end CrossChar
