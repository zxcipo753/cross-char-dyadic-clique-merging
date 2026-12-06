import FifthRepeat
import FifthEnergy
namespace MVFifth
open Finset Function
noncomputable section

def bitRows {I J : Type*} (v : I → J → Bool) (i : I) (q : J) : B₃ := (v i q).toNat
def binMatrix {I : Type*} (u : I → I → Bool) : Matrix I I B₂ :=
  Matrix.of (fun i j ↦ ((u i j).toNat : B₂))

/-- Third moment inside one binary-independent class, with all ambient columns retained. -/
theorem classEnergy {I J T : Type*} [Fintype I] [Fintype J] [Fintype T] [DecidableEq J]
    (U : I → I → Bool) (V : I → J → Bool) (col : I → J)
    (du : ∀ i, U i i=true) (dv : ∀ i, V i (col i)=true)
    (cover : ∀ i q, i≠q → (U i q && V i (col q))=false)
    (ind : LinearIndependent B₂ (fun i q ↦ ((V i q).toNat : B₂)))
    (co : I → Bool → T → B₂) (w : I → T → B₂)
    (forms : ∀ i f q, flag (U i q) f=∑ t, co i f t*w q t) :
    energy (bitRows V) ≤ 4*(binMatrix U).rank*(30+48*(Fintype.card T)^3)*(Fintype.card I)^3 := by
  classical
  let G := J → B₃
  let ts := tripleSum (bitRows V)
  let L (g : G) := {t : Three I // ts t=g}
  let P := Σ g : G, Σ j : L g, {p : L g // U (j.val 0) (p.val 0)=true}
  let six (y : P) : Six I := ![y.2.2.val.val 0,y.2.2.val.val 1,y.2.2.val.val 2,
      y.2.1.val 0,y.2.1.val 1,y.2.1.val 2]
  have unique : Injective six := by
    rintro ⟨g,⟨⟨j,hj⟩,⟨⟨p,hp⟩,flagp⟩⟩⟩ ⟨g',⟨⟨j',hj'⟩,⟨⟨p',hp'⟩,flagp'⟩⟩⟩ es
    have ep : p=p' := by
      funext i; fin_cases i <;> first | exact congrFun es 0 | exact congrFun es 1 | exact congrFun es 2
    have ej : j=j' := by
      funext i; fin_cases i <;> first | exact congrFun es 3 | exact congrFun es 4 | exact congrFun es 5
    subst p'; subst j'
    have hg : g=g' := hj.symm.trans hj'
    cases hg; rfl
  have marked (y : P) : U (six y 3) (six y 0)=true := y.2.2.property
  have eqn (y : P) : hitSum V (six y) := by
    intro q
    exact congrFun (y.2.2.val.property.trans y.2.1.property.symm) q
  let clean (y:P) := Injective (six y)
  have good := markedCount U V col du dv cover ind co w forms (fun t : {y // clean y} ↦ six t.val)
    (unique.comp Subtype.val_injective) (fun t ↦ t.property) (fun t ↦ eqn t.val) (fun t ↦ marked t.val)
  have bad := repeatedCount V ind (fun t : {y // ¬clean y} ↦ six t.val)
    (unique.comp Subtype.val_injective) (fun t ↦ t.property) (fun t ↦ eqn t.val)
  have split : Fintype.card {y // clean y}+Fintype.card {y // ¬clean y}=Fintype.card P := by
    rw [Fintype.card_subtype_compl clean]
    exact Nat.add_sub_of_le (Fintype.card_le_of_injective (fun t : {y // clean y} ↦ t.val) Subtype.val_injective)
  have bound : Fintype.card P ≤ (30+48*(Fintype.card T)^3)*(Fintype.card I)^3 := by
    rw [←split,add_mul,add_comm (30*_)]
    exact Nat.add_le_add good bad
  have diag (i : I) : binMatrix U i i ≠ 0 := by simp [binMatrix,du]
  have recov := fibreRecovery (binMatrix U) diag L (fun _ i ↦ i.val 0)
  have cv (g:G) (t:L g) : (univ.filter (fun u : L g ↦ binMatrix U (t.val 0) (u.val 0) ≠ 0)).card
      = Fintype.card {u : L g // U (t.val 0) (u.val 0)=true} := by
    rw [Fintype.card_subtype]
    congr 1
    apply filter_congr
    intro i _
    cases e : U (t.val 0) (i.val 0) <;> simp [binMatrix,e]
  have cnt : ∑ g : G, ∑ i : L g,
      (univ.filter (fun u : L g ↦ binMatrix U (i.val 0) (u.val 0) ≠ 0)).card=Fintype.card P := by
    simp only [P,Fintype.card_sigma,cv]
  rw [cnt] at recov
  change (∑ g, (Fintype.card (L g))^2) ≤ _
  exact recov.trans (by rw [mul_assoc (4*_)]; exact Nat.mul_le_mul_left _ bound)

/-- Both bit flags are affine functions of a common column factor. -/
theorem affineFlags {I : Type*} (d : ℕ) (U : I → I → Bool) (x y : I → Fin d → B₂)
    (form : ∀ i j, ((U i j).toNat : B₂)=1+∑ t, x i t*y j t) :
    ∃ (co : I → Bool → Option (Fin d) → B₂) (w : I → Option (Fin d) → B₂),
      ∀ i f q, flag (U i q) f=∑ t, co i f t*w q t := by
  let co (i : I) (f : Bool) : Option (Fin d) → B₂ := fun t ↦ t.elim (f.toNat : B₂) (x i)
  let w (q : I) : Option (Fin d) → B₂ := fun t ↦ t.elim 1 (y q)
  refine ⟨co,w,?_⟩
  intro i f q
  rw [Fintype.sum_option]
  change flag (U i q) f=(f.toNat : B₂)*1+∑ t, x i t*y q t
  have algebra : ∀ (v f : Bool) (a:B₂), (v.toNat : B₂)=1+a → flag v f=(f.toNat:B₂)*1+a := by decide
  exact algebra _ _ _ (form i q)

/-- Canonical CRT inputs, rectangular ternary evaluations and an arbitrary finite row set.
The conclusion counts the full third moment including ordered and repeated slots. -/
theorem canonicalThird {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (d : ℕ) (U : I → I → Bool) (V : I → J → Bool) (col : I → J)
    (du : ∀ i, U i i=true) (dv : ∀ i, V i (col i)=true)
    (cover : ∀ i q, i≠q → (U i q && V i (col q))=false)
    (x y : I → Fin d → B₂) (form : ∀ i j, ((U i j).toNat : B₂)=1+∑ t, x i t*y j t) :
    energy (bitRows V) ≤ 312*(d+1)^7*(Fintype.card I)^3 := by
  classical
  obtain ⟨co,w,forms⟩ := affineFlags d U x y form
  let T := Option (Fin d)
  let Vb (i : I) (q : J) : B₂ := (V i q).toNat
  let useRow (i:I) (t:T) := decide (co i true t≠0)
  have cf : ∀ (u v:B₂), (if u≠0 then v else 0)=u*v := by decide
  have bt : ∀ u : Bool, flag u true = (u.toNat:B₂) := by decide
  have unit (i j : I) : (∑ t, if useRow i t then w j t*Vb i (col j) else 0)=
      (1 : Matrix I I B₂) i j := by
    simp only [useRow,decide_eq_true_eq,cf]
    simp_rw [←mul_assoc]
    rw [←sum_mul,←forms,bt]
    by_cases ij : i=j
    · subst j; simp [Vb,du,dv,Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne ij]
      have cv := cover i j ij
      unfold Vb
      cases ha : U i j <;> cases hb : V i (col j) <;> simp_all
  obtain ⟨color,ind⟩ := MVFourth.maskPartition (fun i j ↦ Vb i (col j)) useRow
    (fun t j ↦ w j t) unit
  let matX : Matrix I T B₂ := fun i t ↦ co i true t
  let matY : Matrix T I B₂ := fun t i ↦ w i t
  have factor : binMatrix U=matX*matY := by
    ext i j
    rw [Matrix.mul_apply]
    simpa only [binMatrix,Matrix.of_apply,matX,matY,bt] using forms i true j
  have rankU : (binMatrix U).rank≤d+1 := by
    rw [factor]
    apply (Matrix.rank_mul_le_left _ _).trans
    simpa [T] using matX.rank_le_card_width
  have blocks (c : T) : energy (fun i : {i // color i=c} ↦ bitRows V i.val) ≤
      (4*(d+1)*(30+48*(d+1)^3))*(Fintype.card {i // color i=c})^3 := by
    let C := {i // color i=c}
    let uc (s t:C) := U s.val t.val
    let vc (s:C) := V s.val
    let pickCol (s:C) := col s.val
    let project : (J → B₂) →ₗ[B₂] (I → B₂) :=
      { toFun := fun v i ↦ v (col i)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have fullind : LinearIndependent B₂ (fun t : C ↦ Vb t.val) :=
      LinearIndependent.of_comp project (ind c)
    have rc : (binMatrix uc).rank ≤ d+1 :=
      ((binMatrix U).rank_submatrix_le (fun i : C ↦ i.val) (fun i : C ↦ i.val)).trans rankU
    have localB := classEnergy uc vc pickCol (fun t ↦ du _) (fun t ↦ dv _)
      (fun i q ne ↦ cover i.val q.val (fun h ↦ ne (Subtype.ext h))) fullind
      (fun i ↦ co i.val) (fun i ↦ w i.val) (fun i f q ↦ forms i.val f q.val)
    apply localB.trans
    simp only [Fintype.card_option,Fintype.card_fin]
    gcongr
  have h := partitionEnergy (bitRows V) color _ blocks
  simp only [T,Fintype.card_option,Fintype.card_fin] at h
  apply h.trans
  have le : 30 ≤ 30*(d+1)^3 := Nat.le_mul_of_pos_right 30 (pow_pos (by omega) _)
  calc
    _ ≤ 4*(d+1)*(30*(d+1)^3+48*(d+1)^3)*(d+1)^3*(Fintype.card I)^3 := by gcongr
    _ = _ := by ring

#print axioms classEnergy
#print axioms canonicalThird
end
end MVFifth
