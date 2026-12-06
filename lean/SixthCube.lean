import FifthRank

namespace MVSixth
open Finset Function Matrix
noncomputable section
attribute [local instance] Classical.propDecidable
universe u

/-- The leaves of an ordered full binary tree. -/
def Slot : ℕ → Type
  | 0 => Unit
  | n+1 => Sum (Slot n) (Slot n)

instance slotFintype : (n : ℕ) → Fintype (Slot n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeSum _ _ (slotFintype n) (slotFintype n)

@[simp] theorem slotCard (n : ℕ) : Fintype.card (Slot n) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Slot n ⊕ Slot n) = _
    rw [Fintype.card_sum,ih,pow_succ]; omega

def weight : (n : ℕ) → Slot n → ℤ
  | 0, _ => 1
  | n+1, Sum.inl i => weight n i
  | n+1, Sum.inr i => -weight n i

theorem weightUnit (n : ℕ) (i : Slot n) : weight n i=1 ∨ weight n i= -1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rcases i with i|i
    · exact ih i
    · change -weight n i = 1 ∨ -weight n i = -1
      rcases ih i with hi|hi <;> rw [hi] <;> decide

def alt {G : Type*} [AddCommGroup G] (n : ℕ) (f : Slot n → G) : G :=
  ∑ i, weight n i • f i

@[simp] theorem alt0 {G : Type*} [AddCommGroup G] (f : Slot 0 → G) : alt 0 f = f () := by
  change (∑ i : Unit, (1:ℤ) • f i) = _
  rw [Fintype.sum_unique]; simp

theorem altSucc {G : Type*} [AddCommGroup G] (n : ℕ) (f : Slot (n+1) → G) :
    alt (n+1) f = alt n (fun i ↦ f (Sum.inl i)) - alt n (fun i ↦ f (Sum.inr i)) := by
  unfold alt
  change (∑ i : Slot n ⊕ Slot n, weight (n+1) i • f i) = _
  simp only [Fintype.sum_sum_type,weight,neg_zsmul,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem altSub {G : Type*} [AddCommGroup G] (n : ℕ) (f g : Slot n → G) :
    alt n (fun i ↦ f i-g i) = alt n f-alt n g := by simp [alt,smul_sub,sum_sub_distrib]

def Clique {I F : Type*} [Zero F] (S : I → I → F) (m : ℕ) :=
  {f : Slot m → I // ∀ i j, S (f i) (f j) ≠ 0}

noncomputable instance cliqueFintype {I F : Type*} [Fintype I] [Zero F]
    (S : I → I → F) (m : ℕ) : Fintype (Clique S m) := by classical unfold Clique; infer_instance

def value {I F G : Type*} [Zero F] [AddCommGroup G] (S : I → I → F) (z : I → G)
    (m : ℕ) (f : Clique S m) : G := alt m (fun i ↦ z (f.val i))

def zeros {A G : Type*} [Fintype A] [AddCommGroup G] (n : ℕ) (v : A → G) : ℕ := by
  classical exact Fintype.card {f : Slot n → A // alt n (fun i ↦ v (f i))=0}

def energy {D A G : Type*} [Fintype D] [Fintype A] [AddCommGroup G] (v : A → G) : ℕ := by
  classical exact Fintype.card {t : (D → A) × (D → A) //
    (∑ i, v (t.1 i)) = ∑ i, v (t.2 i)}

theorem energyToZeros {A G : Type*} [Fintype A] [AddCommGroup G] (n : ℕ) (v : A → G) :
    energy (D:=Slot n) v ≤ zeros (n+1) v := by
  classical
  let mk (p : (Slot n → A) × (Slot n → A)) : Slot (n+1) → A := Sum.elim
    (fun i ↦ if weight n i=1 then p.1 i else p.2 i)
    (fun i ↦ if weight n i=1 then p.2 i else p.1 i)
  have eqn (p : (Slot n → A) × (Slot n → A)) :
      alt (n+1) (fun j ↦ v (mk p j)) = (∑ i, v (p.1 i)) - ∑ i, v (p.2 i) := by
    rw [altSucc,←altSub,←sum_sub_distrib]
    unfold alt
    apply sum_congr rfl; intro i _
    rcases weightUnit n i with hi|hi <;> simp [mk,hi]
  let f (p : {t : (Slot n → A) × (Slot n → A) // (∑ i, v (t.1 i)) = ∑ i, v (t.2 i)}) :
      {f : Slot (n+1) → A // alt (n+1) (fun i ↦ v (f i))=0} :=
    ⟨mk p.val,by rw [eqn,p.property,sub_self]⟩
  apply Fintype.card_le_of_injective f
  intro p q e
  have a := congrArg Subtype.val e
  change mk p.val = mk q.val at a
  apply Subtype.ext
  apply Prod.ext <;> funext i <;>
    have l := congrFun a (Sum.inl i) <;> have r := congrFun a (Sum.inr i) <;>
    by_cases h : weight n i=1 <;> simp [mk,h] at l r <;> assumption

/-- Count every fibre separately, then mark every pair of entries that the test requires. -/
theorem fibreSupport {A C T F G : Type*} [Fintype A] [Fintype C] [Fintype T] [Fintype G]
    [Field F] (v : A → G) (l w : A → C → T → F)
    (test : A → A → C → F) (fac : ∀ i j c, test i j c=∑ t, l i c t*w j c t)
    (diag : ∀ i c, test i i c≠0) :
    Fintype.card {p : A × A // v p.1=v p.2} ≤
      4*(Fintype.card T)^(Fintype.card C) *
      Fintype.card {p : A × A // v p.1=v p.2 ∧ ∀ c, test p.1 p.2 c≠0} := by
  classical
  let L (s : G) := {a : A // v a=s}
  let E := {p : A × A // v p.1=v p.2}
  let M := {p : A × A // v p.1=v p.2 ∧ ∀ c, test p.1 p.2 c≠0}
  let a : E ≃ Σ s, L s × L s :=
    { toFun := fun p ↦ ⟨v p.val.2, ⟨p.val.1,p.property⟩, ⟨p.val.2,rfl⟩⟩
      invFun := fun p ↦ ⟨(p.2.1.val,p.2.2.val),p.2.1.property.trans p.2.2.property.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := by rintro ⟨s,⟨x,hx⟩,⟨y,hy⟩⟩; cases hy; rfl }
  let b : M ≃ Σ s, Σ i : L s, {j : L s // ∀ c, test i.val j.val c≠0} :=
    { toFun := fun p ↦ ⟨v p.val.2, ⟨p.val.1,p.property.1⟩, ⟨⟨p.val.2,rfl⟩,p.property.2⟩⟩
      invFun := fun p ↦ ⟨(p.2.1.val,p.2.2.val.val),
        p.2.1.property.trans p.2.2.val.property.symm,p.2.2.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := by rintro ⟨s,⟨x,hx⟩,⟨⟨y,hy⟩,h⟩⟩; cases hy; rfl }
  change Fintype.card E ≤ _ * Fintype.card M
  rw [Fintype.card_congr a,Fintype.card_congr b,Fintype.card_sigma,Fintype.card_sigma,mul_sum]
  apply sum_le_sum
  intro s _
  let H := Matrix.of fun i j : L s ↦ ∏ c, test i.val j.val c
  let X : Matrix (L s) (C→T) F := fun i f ↦ ∏ c, l i.val c (f c)
  let Y : Matrix (C→T) (L s) F := fun f j ↦ ∏ c, w j.val c (f c)
  have fact : H=X*Y := by
    ext i j; rw [Matrix.mul_apply]
    simp only [H,Matrix.of_apply,fac,Fintype.prod_sum,X,Y,Finset.prod_mul_distrib]
  have rk : H.rank≤(Fintype.card T)^(Fintype.card C) := by
    rw [fact]; exact (Matrix.rank_mul_le_left _ _).trans (by simpa using X.rank_le_card_width)
  have dg (i:L s) : H i i≠0 := Finset.prod_ne_zero_iff.mpr (fun c _ ↦ diag _ c)
  have nz (i j:L s) : H i j≠0 ↔ ∀ c, test i.val j.val c ≠ 0 := by simp [H,Finset.prod_ne_zero_iff]
  have bound := MVFifth.diagonalSupport H dg
  simp only [nz] at bound
  simp only [Fintype.card_prod,Fintype.card_sigma,Fintype.card_subtype]
  rw [← sq]
  exact bound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 rk))

end
end MVSixth
