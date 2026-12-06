import FifthTheorem
namespace MVFifth
open Finset Function
noncomputable section

private abbrev pairBins {I G : Type*} [AddCommGroup G] (z : I → G) :=
  Σ t : Three I, {u : Three I // tripleSum z u=tripleSum z t}

private theorem countBins {I G : Type*} [Fintype I] [Fintype G] [AddCommGroup G] [DecidableEq G]
    (z : I → G) : energy z=Fintype.card (pairBins z) := by
  classical
  change energy z = Fintype.card (Σ t : Three I, {u : Three I // tripleSum z u=tripleSum z t})
  rw [Fintype.card_sigma,←Fintype.sum_fiberwise (tripleSum z)]
  unfold energy
  apply sum_congr rfl
  intro s _
  have val (i : {t : Three I // tripleSum z t=s}) : tripleSum z i.val=s := i.property
  simp [val,sq]

/-- Passing from row vectors to tests can only create coincidences. -/
theorem energyMono {I G H : Type*} [Fintype I] [Fintype G] [Fintype H] [AddCommGroup G]
    [AddCommGroup H] [DecidableEq G] [DecidableEq H] (z : I → G) (v : I → H)
    (imp : ∀ t u, tripleSum z u=tripleSum z t → tripleSum v u=tripleSum v t) :
    energy z≤energy v := by
  classical
  rw [countBins,countBins]
  let f (p : pairBins z) : pairBins v := ⟨p.1,⟨p.2.val,imp _ _ p.2.property⟩⟩
  apply Fintype.card_le_of_injective f
  rintro ⟨t,⟨u,h⟩⟩ ⟨t',⟨u',h'⟩⟩ e
  have et : t=t' := congrArg Sigma.fst e
  have eu : u=u' := congrArg (fun p : pairBins v ↦ p.2.val) e
  subst t'; subst u'; rfl

def cflag (t : ZMod 6) : Bool := decide (t=0 ∨ t=4)
def tflag (t : ZMod 6) : Bool := decide (t=0 ∨ t=3)
theorem residues : ∀ t : ZMod 6, t=0 ∨ t=1 ∨ t=3 ∨ t=4 →
    ((cflag t).toNat:B₂)=1+red2 t ∧ ((tflag t).toNat:B₃)=1-red3 t := by decide
theorem separated : ∀ t : ZMod 6, t=1 ∨ t=3 ∨ t=4 → (cflag t && tflag t)=false := by decide

/-- A theorem stated for actual mod-six row vectors: no projective genericity,
rank minimality, symmetry, independent rows, or distinct projections are inputs. -/
theorem canonicalVectors {I : Type*} [Fintype I] (d : ℕ) (u v : I → Fin d → ZMod 6)
    (diag : ∀ i, (∑ l, u i l*v i l)=0)
    (off : ∀ i j, i≠j → (∑ l, u i l*v j l)=1 ∨ (∑ l, u i l*v j l)=3 ∨ (∑ l, u i l*v j l)=4) :
    energy (fun i l ↦ red3 (u i l)) ≤ 312*(d+1)^7*(Fintype.card I)^3 := by
  classical
  let m (i j : I) := ∑ l, u i l*v j l
  let U (i j : I) := cflag (m i j)
  let V (i j : I) := tflag (m i j)
  have ok (i j : I) : m i j=0 ∨ m i j=1 ∨ m i j=3 ∨ m i j=4 := by
    by_cases eqn : i=j
    · subst j; exact Or.inl (diag _)
    · exact Or.inr (off _ _ eqn)
  have bits (i j : I) := residues _ (ok i j)
  have h := canonicalThird (J:=I) d U V id
    (fun i ↦ by simp [U,m,diag,cflag]) (fun i ↦ by simp [V,m,diag,tflag])
    (fun i j ne ↦ separated _ (off i j ne)) (fun i l ↦ red2 (u i l)) (fun i l ↦ red2 (v i l))
    (fun i j ↦ by simpa [U,m,map_sum,map_mul] using (bits i j).1)
  apply le_trans _ h
  apply energyMono
  intro t s eqn
  funext j
  have ev := congrArg (fun p : Fin d → B₃ ↦ ∑ l, p l*red3 (v j l)) eqn
  have tr (i : I) : bitRows V i j = 1-∑ l, red3 (u i l)*red3 (v j l) := by
    simpa [bitRows,V,m,map_sum,map_mul] using (bits i j).2
  change bitRows V (s 0) j+bitRows V (s 1) j+bitRows V (s 2) j =
    bitRows V (t 0) j+bitRows V (t 1) j+bitRows V (t 2) j
  simp only [tr]
  simp only [tripleSum,Pi.add_apply,add_mul,sum_add_distrib] at ev
  linear_combination -ev

#print axioms energyMono
#print axioms canonicalVectors
end
end MVFifth
