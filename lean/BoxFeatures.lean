import SetAlgebra

namespace CrossChar
open Finset Polynomial
noncomputable section

/-- Weak compositions with a slack coordinate, stored one coordinate at a time. -/
def Budget : ℕ → ℕ → Type
  | 0, _ => Unit
  | d+1, h => (j : Fin (h+1)) × Budget d (h-j.val)

instance budgetFintype : (d h : ℕ) → Fintype (Budget d h)
  | 0, _ => inferInstanceAs (Fintype Unit)
  | d+1,h => @Sigma.instFintype _ _ (fun j : Fin (h+1) ↦ budgetFintype d (h-j.val)) _

theorem budgetCard (d h : ℕ) : Fintype.card (Budget d h) = (d+h).choose d := by
  induction d generalizing h with
  | zero => change Fintype.card Unit = (0+h).choose 0; simp
  | succ d ih =>
    change Fintype.card ((j : Fin (h+1)) × Budget d (h-j.val)) = _
    simp only [Fintype.card_sigma,ih]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (d+(h-j)).choose d)]
    rw [show (∑ j ∈ range (h+1), (d+(h-j)).choose d) = ∑ j ∈ range (h+1), (j+d).choose d by
      simpa only [Nat.add_comm d] using (Finset.sum_flip (n:=h) (fun j ↦ (j+d).choose d))]
    rw [Nat.sum_range_add_choose]
    congr 1; omega

private theorem coeffStep {F : Type*} [Field F] (P Q : F[X]) (v h : ℕ) :
    (P*(X*Q+1)^v).coeff h =
      ∑ j : Fin (h+1), (v.choose j.val : F)*(P*Q^j.val).coeff (h-j.val) := by
  classical
  let f (j : ℕ) := if j ≤ h then (v.choose j : F)*(P*Q^j).coeff (h-j) else 0
  have term (j : ℕ) : (P*((X*Q)^j * 1^(v-j) * (v.choose j : F[X]))).coeff h = f j := by
    rw [one_pow,mul_one,mul_pow,show P*(X^j*Q^j*(v.choose j : F[X])) =
        (P*Q^j*(v.choose j : F[X]))*X^j by ring,coeff_mul_X_pow']
    simp [f,coeff_mul_natCast,mul_comm]
  rw [add_pow,Finset.mul_sum,finsetSum_coeff,Fin.sum_univ_eq_sum_range (fun j ↦ (v.choose j : F)*(P*Q^j).coeff (h-j))]
  simp_rw [term]
  have eqn : ∑ j ∈ range (v+1), f j = ∑ j ∈ range (h+1), f j := by
    apply Finset.sum_congr_of_eq_on_inter
    · intro a _ ha; have bad : ¬a ≤ h := by simpa [Nat.lt_succ_iff] using ha
      simp [f,bad]
    · intro a _ ha; have lt : v < a := by simpa using ha
      simp [f,Nat.choose_eq_zero_of_lt lt]
    · intros; rfl
  rw [eqn]
  apply Finset.sum_congr rfl
  intro j hj
  simp [f, Nat.le_of_lt_succ (mem_range.mp hj)]

def colFeature {F : Type*} [Field F] : (d h : ℕ) → (Fin d → ℕ) → Budget d h → F
  | 0, _, _, _ => 1
  | d+1, h, v, ⟨j,t⟩ => ((v 0).choose j.val : F)*colFeature d (h-j.val) (Fin.tail v) t

def rowFeature {F : Type*} [Field F] : (d h : ℕ) → (Fin d → ℕ) → F[X] → Budget d h → F
  | 0, h, _, P, _ => P.coeff h
  | d+1, h, u, P, ⟨j,t⟩ =>
    rowFeature d (h-j.val) (Fin.tail u) (P*(((X+1)^(u 0)).divX)^j.val) t

theorem boxExpansion {F : Type*} [Field F] (d h : ℕ) (u v : Fin d → ℕ) (P : F[X]) :
    (P*(X+1)^(∑ l, u l*v l)).coeff h =
      ∑ t : Budget d h, rowFeature d h u P t * colFeature d h v t := by
  induction d generalizing h P with
  | zero =>
    change _ = ∑ _ : Unit, P.coeff h * 1
    simp
  | succ d ih =>
    let Q : F[X] := ((X+1)^(u 0)).divX
    let R : F[X] := (X+1)^(∑ l, Fin.tail u l * Fin.tail v l)
    have sh : X*Q+1 = (X+1)^(u 0) := by
      have z : ((X+1 : F[X])^(u 0)).coeff 0 = 1 := by rw [coeff_X_add_one_pow]; simp
      have a := X_mul_divX_add ((X+1 : F[X])^(u 0))
      rw [z,C_1] at a
      exact a
    rw [Fin.sum_univ_succ,pow_add,pow_mul,← sh]
    change (P*((X*Q+1)^(v 0)*R)).coeff h = _
    rw [show P*((X*Q+1)^(v 0)*R) = (P*R)*(X*Q+1)^(v 0) by ring, coeffStep]
    change _ = ∑ t : (j : Fin (h+1)) × Budget d (h-j.val), _
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro j _
    rw [show P*R*Q^j.val = (P*Q^j.val)*R by ring]
    dsimp only [R]
    rw [ih, Finset.mul_sum]
    apply sum_congr rfl
    intro t _
    change _ = rowFeature d _ _ _ t * (((v 0).choose j.val : F)*colFeature d _ _ t)
    ring

end
end CrossChar
