import FifthTheorem
namespace MVFifth
open Finset Matrix Function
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

/-- Sharpened intrinsic estimate, with both ranks measured on the designated
principal table and all ternary test columns retained in the energy. -/
theorem intrinsicThird {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (U : I → I → Bool) (V : I → J → Bool) (col : I → J)
    (du : ∀ i, U i i=true) (dv : ∀ i, V i (col i)=true)
    (cover : ∀ i q, i≠q → (U i q && V i (col q))=false) :
    energy (bitRows V) ≤ 4*(binMatrix U).rank^4*
      (30+48*((binMatrix (fun i j ↦ !U i j)).rank+1)^3)*(Fintype.card I)^3 := by
  classical
  let A := binMatrix (fun i j ↦ !U i j)
  let M := binMatrix U
  obtain ⟨l,r,uv⟩ := rankFactors M
  obtain ⟨x,y,av⟩ := rankFactors A
  have bit : ∀ b:Bool, (b.toNat:B₂)=1+(!b).toNat := by decide
  obtain ⟨co,w,forms⟩ := affineFlags A.rank U x y (fun i j ↦ by
    rw [←av]; exact bit _)
  let useRow (i:I) (t:Fin M.rank) := decide (l i t≠0)
  let Vb (i:I) (q:J) : B₂ := (V i q).toNat
  have cf : ∀ (u v:B₂), (if u≠0 then v else 0)=u*v := by decide
  have unit (i j : I) : (∑ t, if useRow i t then r j t*Vb i (col j) else 0)=
      (1 : Matrix I I B₂) i j := by
    simp only [useRow,decide_eq_true_eq,cf]
    simp_rw [←mul_assoc]
    rw [←sum_mul,←uv]
    change ((U i j).toNat:B₂)*((V i (col j)).toNat:B₂)=_
    by_cases ij : i=j
    · subst j; simp [du,dv]
    · rw [Matrix.one_apply_ne ij]
      have cv := cover i j ij
      cases ha : U i j <;> cases hb : V i (col j) <;> simp [ha,hb] at cv ⊢
  obtain ⟨color,inds⟩ := MVFourth.maskPartition (fun i j ↦ Vb i (col j)) useRow (fun t j ↦ r j t) unit
  have blocks (c:Fin M.rank) : energy (fun i : {i // color i=c} ↦ bitRows V i.val) ≤
      (4*M.rank*(30+48*(A.rank+1)^3))*(Fintype.card {i // color i=c})^3 := by
    let C := {i // color i=c}
    let project : (J → B₂) →ₗ[B₂] (I → B₂) :=
      { toFun := fun v i ↦ v (col i)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have fi : LinearIndependent B₂ (fun t : C ↦ Vb t.val) := LinearIndependent.of_comp project (inds c)
    have b := classEnergy (fun i q : C ↦ U i.val q.val) (fun t:C ↦ V t.val) (fun t:C ↦ col t.val)
      (fun t ↦ du _) (fun t ↦ dv _) (fun i q ne ↦ cover i.val q.val (fun h ↦ ne (Subtype.ext h)))
      fi (fun i ↦ co i.val) (fun i ↦ w i.val) (fun i f j ↦ forms i.val f j.val)
    apply b.trans
    simp only [Fintype.card_option,Fintype.card_fin]
    have sub : (binMatrix (fun i q:C ↦ U i.val q.val)).rank ≤ M.rank :=
      M.rank_submatrix_le (fun t:C ↦ t.val) (fun t:C ↦ t.val)
    gcongr
  have result := partitionEnergy (bitRows V) color _ blocks
  rw [Fintype.card_fin] at result
  convert result using 1; unfold M A; ring

#print axioms rankFactors
#print axioms intrinsicThird
end
end MVFifth
