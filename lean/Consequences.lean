import SetSystems
import PrimePowers

namespace CrossChar
open Finset Matrix MVSixth
noncomputable section
attribute [local instance] Classical.propDecidable

theorem setWidthPolynomial (n h : ℕ) : setWidth n h ≤ (n+1)^h := by
  induction h with
  | zero => simp [setWidth]
  | succ h ih =>
    rw [setWidth,Finset.sum_range_succ]
    change setWidth n h + n.choose (h+1) ≤ _
    calc _ ≤ (n+1)^h + n^(h+1) := Nat.add_le_add ih (Nat.choose_le_pow ..)
         _ ≤ (n+1)^h + (n+1)^h*n := by rw [pow_succ]; gcongr; omega
         _ = _ := by ring

theorem setWidthBoolean (n h : ℕ) : setWidth n h ≤ 2^n := by
  rw [setWidth,← Nat.sum_range_choose n]
  by_cases hh : h ≤ n
  · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    intros; omega
  · apply le_of_eq
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    exact Nat.choose_eq_zero_of_lt (by simpa using hj)

theorem setSystemExplicit {I : Type*} [Fintype I] {n p : ℕ} [Fact p.Prime]
    (odd : p ≠ 2) (e : ℕ) (r : I → ℕ) (A B : I → Finset (Fin n))
    (diag : ∀ i, (A i ∩ B i).card ≡ r i [MOD 2*p^e])
    (off : ∀ i j, i ≠ j → ¬ (A i ∩ B j).card ≡ r j [MOD 2*p^e]) :
    (Nat.log 2 (Fintype.card I))^2 ≤ 10*(n+1)*((p^e-1)*bits (n+1)+1) := by
  let h := p^e-1
  have a := Nat.log_mono_right (b:=2) (setWidthBoolean n h)
  rw [Nat.log_pow (by decide)] at a
  have po : setWidth n h ≤ 2^(bits (n+1)*h) := by
    rw [pow_mul]
    exact (setWidthPolynomial n h).trans (Nat.pow_le_pow_left (lePowBits _) _)
  have b := Nat.log_mono_right (b:=2) po
  rw [Nat.log_pow (by decide)] at b
  apply (setSystemLog odd e r A B diag off).trans
  change 10 * max n (Nat.log 2 (setWidth n h)+1) * (Nat.log 2 (setWidth n h)+1) ≤ _
  apply Nat.mul_le_mul
  · exact Nat.mul_le_mul_left _ (max_le (by omega) (by omega))
  · change _ ≤ h*bits (n+1)+1
    rw [Nat.mul_comm h]
    omega

theorem sixExplicit {I : Type*} [Fintype I] {d : ℕ} (u v : I → Fin d → ZMod 6)
    (diag : ∀ i, inner u v i i = 0) (off : ∀ i j, i ≠ j → inner u v i j ≠ 0) :
    (Nat.log 2 (Fintype.card I))^2 ≤ 20*(d+1)*bits (d+1) := by
  let H := primeWidth d 3
  have width : H = setWidth d 2 := by
    simp only [H,primeWidth,Nat.reduceSub,Nat.multichoose_eq, setWidth, Finset.sum_range_succ,
      Finset.sum_range_zero,Nat.choose_zero_right,Nat.choose_one_right]
    rw [show d+2-1=d+1 by omega, Nat.choose_succ_succ d 1,Nat.choose_one_right]
    simp only [show Nat.succ 1=2 from rfl]
    omega
  have h1 := Nat.log_mono_right (b:=2) (width ▸ setWidthBoolean d 2 : H ≤ 2^d)
  rw [Nat.log_pow (by decide)] at h1
  have h2 : H < 2^(2*bits (d+1)) := by
    rw [width,Nat.mul_comm 2,pow_mul]
    exact (setWidthPolynomial d 2).trans_lt (Nat.pow_lt_pow_left
      (Nat.lt_pow_succ_log_self (by decide : 1<2) (d+1)) (by decide))
  have h3 := (Nat.log_lt_of_lt_pow (by dsimp [H]; unfold primeWidth; omega : H ≠ 0) h2)
  have small : max d (bits H) ≤ d+1 := max_le (Nat.le_succ _) (by unfold bits; omega)
  have small2 : bits H ≤ 2*bits (d+1) := by unfold bits at *; omega
  apply (sixLog u v diag off).trans
  calc 10*max d (bits H)*bits H ≤ 10*(d+1)*(2*bits (d+1)) := by gcongr
       _ = _ := by ring

theorem factorExists {I R : Type*} [Fintype I] [CommSemiring R] (M : Matrix I I R) :
    ∃ d : ℕ, ∃ u v : I → Fin d → R, ∀ i j, M i j = inner u v i j := by
  classical
  let e := Fintype.equivFin I
  refine ⟨_,fun i l ↦ M i (e.symm l),fun j l ↦ if l=e j then 1 else 0,?_⟩
  intro i j; simp [inner,mul_ite]

def factorRank {I R : Type*} [Fintype I] [CommSemiring R] (M : Matrix I I R) : ℕ :=
  Nat.find (factorExists M)

theorem coDiagonalLog {I : Type*} [Fintype I] {p : ℕ} [Fact p.Prime] (odd : p ≠ 2)
    (M : Matrix I I (ZMod (2*p))) (diag : ∀ i, M i i = 0) (off : ∀ i j, i ≠ j → M i j ≠ 0) :
    (Nat.log 2 (Fintype.card I))^2 ≤ 10*max (factorRank M) (bits (primeWidth (factorRank M) p))*
      bits (primeWidth (factorRank M) p) := by
  obtain ⟨u,v,h⟩ := Nat.find_spec (factorExists M)
  exact twoPrimeLog odd u v (fun i ↦ (h i i).symm.trans (diag i))
    (fun i j ij z ↦ off i j ij ((h i j).trans z))

/-- Distinct fixed-length sums. Multiplicities in the input are retained in the numerator. -/
theorem sumsetGrowth {I F D H : Type*} [Fintype I] [Field F] [Field D]
    [AddCommGroup H] (U : Matrix I I F) (w : I → H)
    (phi : H →+ (I → D)) (c : I → D) (z : I → I → D) (hz : ∀ i, z i = c - phi (w i))
    (du : ∀ i, U i i ≠ 0) (dz : ∀ i, z i i ≠ 0)
    (cov : ∀ i j, i ≠ j → U i j ≠ 0 → z i j = 0)
    (n k : ℕ) (hk : k ≤ 2^n) (pos : 0 < Fintype.card I) :
    Fintype.card I ^ k ≤ Nat.card (Set.range (fun x : Fin k → I ↦ ∑ j, w (x j))) * sharpLoss U.rank n := by
  classical
  let sumOf (x : Fin k → I) := ∑ j, w (x j)
  let S := Set.range sumOf
  let instS : Fintype S := Fintype.ofFinite S
  let f (x : Fin k → I) : S := ⟨sumOf x,⟨x,rfl⟩⟩
  let B (s : S) := {x : Fin k → I // f x=s}
  let E := {t : (Fin k → I) × (Fin k → I) // sumOf t.1=sumOf t.2}
  let e : E ≃ Σ s, B s × B s :=
    { toFun := fun t ↦ ⟨f t.val.2,⟨t.val.1,Subtype.ext t.property⟩,⟨t.val.2,rfl⟩⟩
      invFun := fun t ↦ ⟨(t.2.1.val,t.2.2.val),congrArg Subtype.val (t.2.1.property.trans t.2.2.property.symm)⟩
      left_inv := fun _ ↦ rfl
      right_inv := by rintro ⟨s,⟨x,hx⟩,⟨y,hy⟩⟩; cases hy; rfl }
  have ee : energy (D:=Fin k) w = ∑ s : S, (Fintype.card (B s))^2 := by
    calc energy (D:=Fin k) w = Fintype.card E := by
           unfold energy
           exact congrArg (fun inst : Fintype E ↦ @Fintype.card E inst) (Subsingleton.elim _ _)
         _ = Fintype.card ((s : S) × B s × B s) := Fintype.card_congr e
         _ = _ := by rw [Fintype.card_sigma]; simp only [Fintype.card_prod,sq]
  have total := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma,Fintype.card_fun,Fintype.card_fin] at total
  have cs := sq_sum_le_card_mul_sum_sq (s:=(univ : Finset S)) (f:=fun s ↦ Fintype.card (B s))
  change (∑ s : S, Fintype.card (B s))^2 ≤ _ at cs
  rw [show (∑ s : S, Fintype.card (B s)) = Fintype.card I^k from total,← ee,card_univ] at cs
  have upper := (affineEnergy (P:=Fin k) w z c phi hz).trans (Ordered.matrixEnergy U z du dz cov n k hk pos)
  have m := cs.trans (Nat.mul_le_mul_left _ upper)
  rw [sq,← Nat.mul_assoc] at m
  change Fintype.card I^k ≤ Nat.card S * _
  rw [Nat.card_eq_fintype_card]
  exact Nat.le_of_mul_le_mul_right m (pow_pos pos _)

end
end CrossChar
