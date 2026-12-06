import SixthCube
namespace MVSixth
open Finset Function
noncomputable section
attribute [local instance] Classical.propDecidable

def first : (n : ℕ) → Slot n
  | 0 => ()
  | n+1 => Sum.inl (first n)

/-- If every used label has a second occurrence, at most half the positions
carry distinct labels. The encoding retains their order and multiplicity. -/
theorem coding {P I X : Type*} [Fintype P] [Fintype I] [Fintype X] (base : P) (k : ℕ)
    (hp : Fintype.card P≤2*k) (f : X → P → I) (inj : Injective f)
    (twice : ∀ x p, ∃ q, q≠p ∧ f x q=f x p) :
    Fintype.card X≤(Fintype.card I)^k * k^(Fintype.card P) := by
  classical
  have rep (x : X) : ∃ c : (Fin k → I) × (P → Fin k), ∀ p, c.1 (c.2 p)=f x p := by
    let R := Set.range (f x)
    let lift (p : P) : R := ⟨f x p,⟨p,rfl⟩⟩
    have two (y : R) : 2≤Fintype.card {p : P // lift p=y} := by
      obtain ⟨p,hp'⟩ := y.property
      obtain ⟨q,ne,hq⟩ := twice x p
      have l : lift p=y := Subtype.ext hp'
      have r : lift q=y := Subtype.ext (hq.trans hp')
      have nne : (⟨q,r⟩ : {p : P // lift p=y}) ≠ ⟨p,l⟩ := fun e ↦ ne (congrArg Subtype.val e)
      exact (Fintype.one_lt_card_iff.mpr ⟨_,_,nne⟩)
    have size : Fintype.card R≤k := by
      have a := Fintype.card_congr (Equiv.sigmaFiberEquiv lift)
      rw [Fintype.card_sigma] at a
      have l := Finset.sum_le_sum (s:= (univ : Finset R)) (fun y _ ↦ two y)
      simp only [Finset.sum_const,card_univ,smul_eq_mul] at l
      omega
    let idx (y : R) := Fin.castLE size (Fintype.equivFin R y)
    let decode (i : Fin k) : I := if hy : ∃ y : R, idx y=i then (Classical.choose hy).val else f x base
    have one : Injective idx := fun _ _ e ↦ (Fintype.equivFin R).injective (Fin.ext (congrArg (fun j : Fin k ↦ j.val) e))
    refine ⟨(decode,fun p ↦ idx (lift p)),?_⟩
    intro p
    have ok : ∃ y : R, idx y=idx (lift p) := ⟨_,rfl⟩
    simp only [decode,dite_eq_left ok]
    exact congrArg Subtype.val (one (Classical.choose_spec ok))
  let c (x:X) := Classical.choose (rep x)
  have cinj : Injective c := by
    intro x y h
    apply inj; funext p
    have hx := Classical.choose_spec (rep x) p
    have hy := Classical.choose_spec (rep y) p
    change (c x).1 ((c x).2 p)=_ at hx
    rw [h] at hx
    exact hx.symm.trans hy
  simpa using Fintype.card_le_of_injective c cinj

/-- On a clique the test columns are a diagonal matrix. Evaluating a zero
signed sum at a singleton label would give a nonzero unit multiple. -/
theorem terminal {I F D : Type*} [Fintype I] [Zero F] [AddCommGroup D]
    (S : I → I → F) (z : I → I → D) (diag : ∀ i, z i i≠0)
    (cover : ∀ i j, i≠j → S i j≠0 → z i j=0) (n : ℕ) :
    zeros 0 (value S z (n+1)) ≤ (Fintype.card I)^(2^n) * (2^n)^(2^(n+1)) := by
  classical
  let X := {f : Slot 0 → Clique S (n+1) // alt 0 (fun i ↦ value S z (n+1) (f i))=0}
  let word (x : X) := (x.val ()).val
  have inj : Injective word := by
    intro x y e; apply Subtype.ext; funext i; cases i
    exact Subtype.ext e
  have twice (x : X) (p : Slot (n+1)) : ∃ q, q≠p ∧ word x q=word x p := by
    by_contra! hn
    have v := x.property
    rw [alt0] at v
    have col := congrFun v (word x p)
    change (∑ q, weight (n+1) q • z (word x q)) (word x p)=0 at col
    simp only [Finset.sum_apply,Pi.smul_apply] at col
    rw [Finset.sum_eq_single p] at col
    · rcases weightUnit (n+1) p with h|h <;> simp [h,diag] at col
    · intro j _ ne
      have hz := cover (word x j) (word x p) (hn j ne) ((x.val ()).property j p)
      simp [hz]
    · simp
  have res := coding (first (n+1)) (2^n) (by rw [slotCard,pow_succ]; omega) word inj twice
  have same : zeros 0 (value S z (n+1))=Fintype.card X := by
    unfold zeros
    exact congrArg (fun inst : Fintype X ↦ @Fintype.card X inst) (Subsingleton.elim _ _)
  rw [same]
  simpa only [slotCard] using res

#print axioms coding
#print axioms terminal
end
end MVSixth
