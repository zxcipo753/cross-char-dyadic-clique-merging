import FifthRank
import FifthLocal

namespace MVFifth
open Finset
open Function
theorem fibreCount {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (n : ℕ) (h : ∀ y, Fintype.card {x // f x = y} ≤ n) :
    Fintype.card X ≤ Fintype.card Y * n := by
  classical
  calc
    Fintype.card X = Fintype.card (Σ y, {x // f x = y}) :=
      Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm
    _ = ∑ y, Fintype.card {x // f x = y} := Fintype.card_sigma
    _ ≤ ∑ _ : Y, n := sum_le_sum (fun y _ ↦ h y)
    _ = _ := by simp

theorem twoOrders {X I : Type*} [Fintype X] (j k : X → I)
    (inj : Injective (fun t ↦ (j t,k t)))
    (alternatives : ∀ s t, (j s=j t ∧ k s=k t) ∨ (j s=k t ∧ k s=j t)) :
    Fintype.card X ≤ 2 := by
  classical
  by_cases e : Nonempty X
  · let a := Classical.choice e
    let code (s : X) : Bool := decide (j s=j a ∧ k s=k a)
    have val (s : X) (hs : code s = false) : j s=k a ∧ k s=j a := by
      rcases alternatives s a with h|h
      · simp [code,h] at hs
      · exact h
    apply (Fintype.card_le_of_injective code ?_).trans (by decide)
    intro s t eqn
    by_cases hs : code s=true
    · have ht : code t=true := eqn ▸ hs
      have x : j s=j a ∧ k s=k a := by simpa [code] using hs
      have y : j t=j a ∧ k t=k a := by simpa [code] using ht
      exact inj (Prod.ext (x.1.trans y.1.symm) (x.2.trans y.2.symm))
    · have x := val s (by simpa using hs)
      have y := val t (by simpa [←eqn] using hs)
      exact inj (Prod.ext (x.1.trans y.1.symm) (x.2.trans y.2.symm))
  · let : IsEmpty X := not_nonempty_iff.mp e
    simp

def flag (u f : Bool) : B₂ := if u=f then 1 else 0
theorem onesFlag : ∀ a b c f : Bool,
    flag a true * flag b true * flag c f ≠ 0 ↔ a=true ∧ b=true ∧ c=f := by decide

/-- Each fibre of the certificate encoding has size at most six times the cubic
feature dimension. The row indices and the set of test columns may differ. -/
theorem certifiedFibre {X I J T : Type*} [Fintype X] [Fintype I] [Fintype T]
    (U : I → I → Bool) (V : I → J → Bool) (col : I → J)
    (diag : ∀ i, U i i=true)
    (cover : ∀ i q, i≠q → (U i q && V i (col q)) = false)
    (ind : LinearIndependent B₂ (fun i q ↦ ((V i q).toNat : B₂)))
    (co : I → Bool → T → B₂) (w : I → T → B₂)
    (forms : ∀ i f q, flag (U i q) f=∑ t, co i f t*w q t)
    (s f : Bool) (p j k : X → I) (key : J → B₃)
    (inject : Injective (fun t ↦ (p t,j t,k t))) (ne : ∀ t, j t≠k t)
    (own : ∀ t, U (j t) (p t)=true ∧ U (k t) (p t)=f)
    (rep : ∀ t q, key q = ((V (p t) q).toNat : B₃) - (V (j t) q).toNat + signedBit s (V (k t) q))
    (sep : ∀ t e, (f && e) = false → key (col (p t)) ≠ signedBit s e) :
    Fintype.card X ≤ 6*(Fintype.card T)^3 := by
  classical
  let S := Set.range p
  let project (t : X) : S := ⟨p t,t,rfl⟩
  let pick (i : S) := Classical.choose i.property
  have picked (i : S) : p (pick i)=i.val := Classical.choose_spec i.property
  let M : Matrix S S B₂ := Matrix.of fun i q ↦
    flag (U i.val q.val) true * flag (U (j (pick i)) q.val) true * flag (U (k (pick i)) q.val) f
  have nz (i q : S) : M i q ≠ 0 ↔ U i.val q.val=true ∧ U (j (pick i)) q.val=true ∧
      U (k (pick i)) q.val=f := onesFlag _ _ _ _
  have live (q : S) : ∃ i, M i q≠0 := by
    refine ⟨q,(nz q q).mpr ⟨diag _,?_⟩⟩
    simpa only [picked] using own (pick q)
  have sparse (i : S) : (univ.filter fun q ↦ M i q≠0).card ≤ 3 := by
    let F : Finset I := {i.val,j (pick i),k (pick i)}
    have st : (univ.filter fun q ↦ M i q≠0).card ≤ F.card := by
      apply card_le_card_of_injOn (fun q : S ↦ q.val)
      · intro q hq
        have hit := (nz _ _).mp (mem_filter.mp hq).2
        have rep' (t : I) : key (col t) = ((V i.val (col t)).toNat : B₃) -
            (V (j (pick i)) (col t)).toNat + signedBit s (V (k (pick i)) (col t)) := by
          simpa only [picked] using rep (pick i) (col t)
        have sep' (e : Bool) (h : (f && e) = false) : key (col q.val) ≠ signedBit s e := by
          simpa only [picked] using sep (pick q) e h
        have he := certificateSupport U (fun l t ↦ V l (col t)) cover i.val (j (pick i)) (k (pick i))
          q.val s f (fun t ↦ key (col t)) rep' sep' hit
        simpa [F] using he
      · exact Subtype.val_injective.injOn
    exact st.trans (Finset.card_le_three)
  have mr : M.rank ≤ (Fintype.card T)^3 := by
    have id : M = Matrix.of fun i q ↦ (∑ t, co i.val true t*w q.val t)*
        (∑ t, co (j (pick i)) true t*w q.val t)*(∑ t, co (k (pick i)) f t*w q.val t) := by
      ext i q
      simp only [M, Matrix.of_apply, forms]
    rw [id]
    apply cubicTests
  have cap := (sparseRows M live 3 sparse).trans (Nat.mul_le_mul_left 3 mr)
  have per (i : S) : Fintype.card {t // project t=i} ≤ 2 := by
    let Y := {t // project t=i}
    have piv (t : Y) : p t.val=i.val := congrArg Subtype.val t.property
    apply twoOrders (fun t : Y ↦ j t.val) (fun t : Y ↦ k t.val)
    · intro t u e
      apply Subtype.ext
      apply inject
      exact Prod.ext ((piv t).trans (piv u).symm) e
    · intro t u
      apply signedPairUnique V ind false s _ _ _ _ (ne t.val)
      intro q
      have v := (rep t.val q).symm.trans (rep u.val q)
      simp only [piv] at v
      unfold signedBit
      simp only [Bool.false_eq_true,ite_false]
      change -((V (j t.val) q).toNat : B₃) + signedBit s (V (k t.val) q) =
        -((V (j u.val) q).toNat : B₃) + signedBit s (V (k u.val) q)
      linear_combination v
  exact (fibreCount project 2 per).trans (by nlinarith only [cap])

/-- Lift the directed estimate separately on every sum fibre, allowing repeated
first labels in its submatrix and repeated coordinates in triples. -/
theorem fibreRecovery {I S : Type*} [Fintype I] [Fintype S] (U : Matrix I I B₂)
    (diag : ∀ i, U i i ≠ 0) (T : S → Type*) [∀ s, Fintype (T s)] (first : ∀ s, T s → I) :
    ∑ s, (Fintype.card (T s))^2 ≤ 4*U.rank*
      ∑ s, ∑ i : T s, (univ.filter (fun j : T s ↦ U (first s i) (first s j) ≠ 0)).card := by
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro s _
  let M := U.submatrix (first s) (first s)
  exact (diagonalSupport M (fun i ↦ diag _)).trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 4 (U.rank_submatrix_le _ _)))

#print axioms certifiedFibre
#print axioms fibreRecovery
end MVFifth
