import FifthClass
set_option maxHeartbeats 1200000
namespace MVFifth
open Finset Function
noncomputable section
def tripleSum {I G : Type*} [AddCommGroup G] (z : I → G) (t : Three I) : G :=
  z (t 0)+z (t 1)+z (t 2)
def energy {I G : Type*} [Fintype I] [Fintype G] [AddCommGroup G] [DecidableEq G] (z : I → G) : ℕ :=
  ∑ s : G, (Fintype.card {t : Three I // tripleSum z t=s})^2

private def tripleEquiv (I : Type*) : Three I ≃ (I×I×I) where
  toFun t := (t 0,t 1,t 2)
  invFun t := ![t.1,t.2.1,t.2.2]
  left_inv t := by funext i; fin_cases i <;> rfl
  right_inv t := rfl

def coeff {I G : Type*} [Fintype I] [AddCommGroup G] (z : I → G) (ψ : AddChar G ℂ) : ℂ :=
  ∑ i, ψ (z i)

theorem sixthMoment {I G : Type*} [Fintype I] [Fintype G] [AddCommGroup G] [DecidableEq G]
    (z : I → G) : ∑ ψ : AddChar G ℂ, ‖coeff z ψ‖^6 = (Fintype.card G : ℝ)*(energy z : ℝ) := by
  classical
  let d (s : G) := Fintype.card {t : Three I // tripleSum z t=s}
  have cube (ψ : AddChar G ℂ) : (coeff z ψ)^3 = ∑ s : G, (d s : ℂ)*ψ s := by
    calc
      (coeff z ψ)^3 = ∑ t : I×I×I, ψ (z t.1+z t.2.1+z t.2.2) := by
        simp only [coeff,Fintype.sum_prod_type,AddChar.map_add_eq_mul,pow_succ,pow_zero,one_mul,
          sum_mul,mul_sum]
        apply sum_congr rfl; intro i _
        apply sum_congr rfl; intro j _
        apply sum_congr rfl; intro k _
        ring
      _ = ∑ t : Three I, ψ (tripleSum z t) := (Equiv.sum_comp (tripleEquiv I)
        (fun t : I×I×I ↦ ψ (z t.1+z t.2.1+z t.2.2))).symm
      _ = _ := by
        rw [← Fintype.sum_fiberwise (tripleSum z)]
        apply sum_congr rfl; intro s _
        have zc (i : {t : Three I // tripleSum z t=s}) : tripleSum z i.val=s := i.property
        simp [d,zc]
  have single (ψ : AddChar G ℂ) : ((‖coeff z ψ‖^6 : ℝ) : ℂ) =
      ∑ x : G, ∑ y : G, ((d x : ℂ)*d y)*ψ (y-x) := by
    have norm : ((‖coeff z ψ‖^6 : ℝ) : ℂ) =
        (coeff z ψ)^3 * (starRingEnd ℂ) ((coeff z ψ)^3) := by
      rw [Complex.mul_conj',norm_pow]; push_cast; ring
    rw [norm, cube, map_sum]
    simp only [sum_mul,mul_sum,map_mul, map_natCast]
    apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro y _
    rw [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_inv,
      Complex.inv_eq_conj (ψ.norm_apply _)]
    ring
  have e : (∑ ψ : AddChar G ℂ, ((‖coeff z ψ‖^6 : ℝ) : ℂ)) =
      (Fintype.card G : ℂ)*(energy z : ℂ) := by
    simp_rw [single]
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset (AddChar G ℂ))) (t := (univ : Finset G))]
    simp_rw [←mul_sum,AddChar.sum_apply_eq_ite,sub_eq_zero]
    simp [energy,d,Nat.cast_sum,pow_two,mul_comm]
    exact (mul_sum ..).symm
  exact_mod_cast e

/-- Finite Minkowski plus Cauchy–Schwarz, applied to the actual character
coefficients of an indexed family partitioned into possibly empty classes. -/
theorem partitionEnergy {I G C : Type*} [Fintype I] [Fintype G] [Fintype C] [AddCommGroup G]
    [DecidableEq G] [DecidableEq C] (z : I → G) (color : I → C) (B : ℕ)
    (blocks : ∀ c, energy (fun i : {i // color i=c} ↦ z i.val) ≤
      B*(Fintype.card {i // color i=c})^3) :
    energy z ≤ B*(Fintype.card C)^3*(Fintype.card I)^3 := by
  classical
  let n (c:C) := Fintype.card {i // color i=c}
  let : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩
  let W := PiLp 6 (fun _ : AddChar G ℂ ↦ ℂ)
  let classF (c:C) : W := WithLp.toLp 6 (coeff (fun i : {i // color i=c} ↦ z i.val))
  let full : W := WithLp.toLp 6 (coeff z)
  have norm6 (v : W) : ‖v‖^6=∑ ψ : AddChar G ℂ, ‖v ψ‖^6 := by
    rw [PiLp.norm_eq_sum (p:=6) (by norm_num) v]
    norm_num
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
    norm_num
  have ns : ∑ c, n c = Fintype.card I := by
    rw [←Fintype.card_sigma]; exact Fintype.card_congr (Equiv.sigmaFiberEquiv color)
  have fullsum : ∑ c, classF c=full := by
    ext ψ
    change (WithLp.ofLp (∑ c, classF c)) ψ = coeff z ψ
    rw [WithLp.ofLp_sum,Finset.sum_apply]
    simpa [classF,coeff] using
      (Fintype.sum_fiberwise color (fun i ↦ ψ (z i)))
  let D : ℝ := ((Fintype.card G : ℝ)*B)^(1/(6:ℝ))
  have Dpos : 0≤D := Real.rpow_nonneg (by positivity) _
  have Dpow : D^6=(Fintype.card G : ℝ)*B := by
    dsimp [D]; rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]; norm_num
  have localBound (c : C) : ‖classF c‖ ≤ D*Real.sqrt (n c) := by
    apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ)≠0) (by positivity : 0≤D*Real.sqrt (n c))
    rw [norm6,mul_pow,Dpow]
    have hom := sixthMoment (fun i : {i // color i=c} ↦ z i.val)
    change (∑ ψ, ‖coeff (fun i : {i // color i=c} ↦ z i.val) ψ‖^6) ≤ _
    rw [hom]
    have hc : (energy (fun i : {i // color i=c} ↦ z i.val) : ℝ) ≤ (B:ℝ)*(n c : ℝ)^3 := by
      exact_mod_cast blocks c
    have sr := Real.sq_sqrt (show (0:ℝ)≤n c by positivity)
    calc
      _ ≤ (Fintype.card G : ℝ)*((B:ℝ)*(n c : ℝ)^3) := by gcongr
      _ = _ := by rw [show Real.sqrt (n c : ℝ)^6=((Real.sqrt (n c : ℝ))^2)^3 by ring,sr]; ring
  have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset C))
    (f := fun c ↦ Real.sqrt (n c : ℝ))
  have squ (c:C) : (Real.sqrt (n c : ℝ))^2=n c := Real.sq_sqrt (by positivity)
  simp only [card_univ,squ] at cs
  have nr : ∑ c, (n c : ℝ) = Fintype.card I := by exact_mod_cast ns
  have sumNorm : ‖full‖ ≤ D*(∑ c, Real.sqrt (n c)) := calc
    _ = ‖∑ c, classF c‖ := by rw [fullsum]
    _ ≤ ∑ c, ‖classF c‖ := norm_sum_le univ classF
    _ ≤ ∑ c, D*Real.sqrt (n c) := sum_le_sum (fun c _ ↦ localBound c)
    _ = _ := (mul_sum ..).symm
  have cc : (∑ c, Real.sqrt (n c))^2 ≤ (Fintype.card C : ℝ)*Fintype.card I := by
    simpa only [nr] using cs
  have hh : ‖full‖^6 ≤ ((Fintype.card G:ℝ)*B)*(((Fintype.card C:ℝ)*Fintype.card I)^3) := calc
    _ ≤ (D*(∑ c,Real.sqrt (n c)))^6 := pow_le_pow_left₀ (norm_nonneg _) sumNorm 6
    _ = ((Fintype.card G : ℝ)*B) * (((∑ c,Real.sqrt (n c))^2)^3) := by rw [←Dpow]; ring
    _ ≤ _ := by gcongr
  rw [norm6] at hh
  change (∑ ψ, ‖coeff z ψ‖^6) ≤ _ at hh
  rw [sixthMoment] at hh
  have gpos : (0:ℝ)<Fintype.card G := by exact_mod_cast Fintype.card_pos
  have ht : (energy z : ℝ) ≤ (B:ℝ)*(Fintype.card C:ℝ)^3*(Fintype.card I:ℝ)^3 := by
    apply (le_of_mul_le_mul_left _ gpos)
    convert hh using 1; ring
  exact_mod_cast ht

#print axioms sixthMoment
#print axioms partitionEnergy
end
end MVFifth
