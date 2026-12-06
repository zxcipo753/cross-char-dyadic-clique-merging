import FifthClass
namespace MVFifth
open Finset Function
def side {I : Type*} (x : Six I) (b : Bool) : Three I :=
  if b then ![x 3,x 4,x 5] else ![x 0,x 1,x 2]
def rot {I : Type*} (v : Three I) (k : Fin 3) : Three I := fun i ↦ v (k+i)
abbrev Tag := (Fin 3 × Fin 3) ⊕ (Bool × Fin 3)
def view {I : Type*} (c : Tag) (x : Six I) : Three I × Three I :=
  match c with
  | .inl (i,j) => (rot (side x false) i,rot (side x true) j)
  | .inr (b,i) => (rot (side x b) i,side x (!b))
def valid {I : Type*} (c : Tag) (x : Six I) : Prop :=
  match c with
  | .inl _ => (view c x).1 0=(view c x).2 0
  | .inr _ => (view c x).1 0=(view c x).1 1 ∧ (view c x).1 2≠(view c x).2 2

theorem dupTag {I : Type*} (x : Six I) (bad : ¬Injective x) : ∃ c, valid c x := by
  classical
  by_contra! no
  have cross (i j : Fin 3) : side x false i≠side x true j := by
    simpa [valid,view,rot] using no (.inl (i,j))
  have diff (b : Bool) (i : Fin 3) : side x b i≠side x b (i+1) := by
    intro h
    apply no (.inr (b,i))
    refine ⟨by simpa [view, rot] using h, ?_⟩
    cases b
    · exact cross (i+2) 2
    · exact Ne.symm (cross 2 (i+2))
  have inside (b : Bool) : Injective (side x b) := by
    intro i j e
    by_contra! ne
    have form : ∀ i j : Fin 3, i≠j → j=i+1 ∨ i=j+1 := by decide
    rcases form i j ne with w|w
    · exact diff b i (w ▸ e)
    · exact diff b j (w ▸ e.symm)
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  have left (r : Fin 3) : x (e (Sum.inl r))=side x false r := by fin_cases r <;> rfl
  have right (r : Fin 3) : x (e (Sum.inr r))=side x true r := by fin_cases r <;> rfl
  apply bad
  intro i j eqn
  obtain ⟨a,rfl⟩ := e.surjective i
  obtain ⟨b,rfl⟩ := e.surjective j
  rcases a with a|a <;> rcases b with b|b
  · exact congrArg (fun r : Fin 3 ↦ e (Sum.inl r))
      (inside false (by simpa only [left] using eqn))
  · exact False.elim (cross a b (by simpa only [left,right] using eqn))
  · exact False.elim (cross b a (by simpa only [left,right] using eqn.symm))
  · exact congrArg (fun r : Fin 3 ↦ e (Sum.inr r))
      (inside true (by simpa only [right] using eqn))

theorem viewInj {I : Type*} (c : Tag) : Injective (@view I c) := by
  have unrot (r : Fin 3) {a b : Three I} (h : rot a r=rot b r) : a=b := by
    funext i
    simpa [rot] using congrFun h (i-r)
  have sides {x y : Six I} (f : side x false=side y false) (t : side x true=side y true) : x=y := by
    funext i; fin_cases i <;> first
      | exact congrFun f 0 | exact congrFun f 1 | exact congrFun f 2
      | exact congrFun t 0 | exact congrFun t 1 | exact congrFun t 2
  intro x y e
  rcases c with ⟨i,j⟩|⟨b,i⟩
  · exact sides (unrot i (congrArg Prod.fst e)) (unrot j (congrArg Prod.snd e))
  · cases b
    · exact sides (unrot i (congrArg Prod.fst e)) (congrArg Prod.snd e)
    · exact sides (congrArg Prod.snd e) (unrot i (congrArg Prod.fst e))

def eval3 {I J : Type*} (V : I → J → Bool) (t : Three I) (q : J) : B₃ :=
  (V (t 0) q).toNat + (V (t 1) q).toNat + (V (t 2) q).toNat
theorem viewSum {I J : Type*} (V : I → J → Bool) (x : Six I) (h : hitSum V x)
    (c : Tag) (q : J) : eval3 V (view c x).1 q=eval3 V (view c x).2 q := by
  have rc (t : Three I) (r : Fin 3) : eval3 V (rot t r) q=eval3 V t q := by
    fin_cases r <;> unfold eval3 rot <;> (first | rfl | norm_num; ring)
  have e : eval3 V (side x false) q = eval3 V (side x true) q := h q
  rcases c with ⟨i,j⟩|⟨b,i⟩
  · exact (rc (side x false) i).trans (e.trans (rc (side x true) j).symm)
  · cases b
    · exact (rc (side x false) i).trans e
    · exact (rc (side x true) i).trans e.symm

theorem plusPair {I J : Type*} [Fintype I] (v : I → J → Bool)
    (ind : LinearIndependent B₂ (fun i j ↦ ((v i j).toNat : B₂)))
    (i j k l : I) (eqn : ∀ q, ((v i q).toNat : B₃)+(v j q).toNat =
      ((v k q).toNat : B₃)+(v l q).toNat) :
    (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  by_cases e : i=j
  · subst j
    by_cases w : k=l
    · subst l
      have same : (fun q ↦ ((v i q).toNat : B₂)) = (fun q ↦ ((v k q).toNat : B₂)) := by
        funext q; rw [twiceBitInjective _ _ (eqn q)]
      exact Or.inl ⟨ind.injective same,ind.injective same⟩
    · rcases signedPairUnique v ind true true k l i i w (fun q ↦ (eqn q).symm) with H|H <;>
        exact False.elim (w (H.1.trans H.2.symm))
  · exact signedPairUnique v ind true true i j k l e eqn

/-- Count both cross-side and same-side repeated slots, including constant triples. -/
theorem repeatedCount {X I J : Type*} [Fintype X] [Fintype I]
    (V : I → J → Bool) (ind : LinearIndependent B₂ (fun i j ↦ ((V i j).toNat : B₂)))
    (x : X → Six I) (xi : Injective x) (bad : ∀ t, ¬Injective (x t)) (eqn : ∀ t, hitSum V (x t)) :
    Fintype.card X ≤ 30*(Fintype.card I)^3 := by
  classical
  let tag (t : X) := Classical.choose (dupTag (x t) (bad t))
  have ok (t : X) : valid (tag t) (x t) := Classical.choose_spec (dupTag (x t) (bad t))
  let pack (c : Tag) (z : Six I) : Three I :=
    match c with
    | .inl _ => (view c z).1
    | .inr _ => ![(view c z).1 0,(view c z).2 0,(view c z).2 1]
  let encode (t : X) := (tag t,pack (tag t) (x t))
  have per (st : Tag × Three I) : Fintype.card {t // encode t=st} ≤ 2 := by
    rcases st with ⟨s,z⟩
    let Y := {t // encode t=(s,z)}
    let l (t : Y) := (view s (x t.val)).1
    let r (t : Y) := (view s (x t.val)).2
    have vt (t : Y) : valid s (x t.val) := by
      have g : tag t.val=s := congrArg Prod.fst t.property
      simpa only [g] using ok t.val
    have packed (t : Y) : pack s (x t.val)=z := by
      have g : tag t.val=s := congrArg Prod.fst t.property
      simpa only [encode,g] using congrArg Prod.snd t.property
    have sums (t : Y) (q : J) : eval3 V (l t) q=eval3 V (r t) q :=
      viewSum V (x t.val) (eqn t.val) s q
    have recov {t u : Y} (hl : l t=l u) (hr : r t=r u) : t=u :=
      Subtype.ext (xi (viewInj s (Prod.ext hl hr)))
    cases s with
    | inl ij =>
      have ps (t : Y) : l t=z := packed t
      have first (t : Y) : r t 0=z 0 := (vt t).symm.trans (congrFun (ps t) 0)
      apply twoOrders (fun t : Y ↦ r t 1) (fun t : Y ↦ r t 2)
      · intro t u e
        apply recov ((ps t).trans (ps u).symm)
        funext i; fin_cases i
        · exact (first t).trans (first u).symm
        · exact congrArg Prod.fst e
        · exact congrArg Prod.snd e
      · intro t u
        apply plusPair V ind
        intro q
        have mid : eval3 V (l t) q=eval3 V (l u) q := by rw [ps t,ps u]
        have h := (sums t q).symm.trans (mid.trans (sums u q))
        simp only [eval3,first] at h
        linear_combination h
    | inr bi =>
      have a (t : Y) : l t 0=z 0 := congrFun (packed t) 0
      have b (t : Y) : l t 1=z 0 := (vt t).1.symm.trans (a t)
      have c (t : Y) : r t 0=z 1 := congrFun (packed t) 1
      have d (t : Y) : r t 1=z 2 := congrFun (packed t) 2
      apply twoOrders (fun t : Y ↦ l t 2) (fun t : Y ↦ r t 2)
      · intro t u e
        apply recov <;> funext i <;> fin_cases i
        · exact (a t).trans (a u).symm
        · exact (b t).trans (b u).symm
        · exact congrArg Prod.fst e
        · exact (c t).trans (c u).symm
        · exact (d t).trans (d u).symm
        · exact congrArg Prod.snd e
      · intro t u
        apply signedPairUnique V ind true false _ _ _ _ (vt t).2
        intro q
        have ht := sums t q
        have hu := sums u q
        simp only [eval3,a,b,c,d] at ht hu
        change ((V (l t 2) q).toNat : B₃) + -((V (r t 2) q).toNat : B₃) =
          ((V (l u 2) q).toNat : B₃) + -((V (r u 2) q).toNat : B₃)
        linear_combination ht-hu
  have c := fibreCount encode 2 per
  simp only [Tag,Three,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fun,
    Fintype.card_fin] at c
  convert c using 1; ring

#print axioms repeatedCount
end MVFifth
