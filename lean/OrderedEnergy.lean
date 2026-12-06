import OrderedMerge

namespace CrossChar

def sharpLoss (r n : ℕ) := r^((2^(n+1)).choose 2) * (2^n)^(2^(n+1))

theorem sharpLossMono {a b : ℕ} (ab : a ≤ b) (n : ℕ) : sharpLoss a n ≤ sharpLoss b n := by
  unfold sharpLoss
  gcongr

namespace Ordered
open Finset Function MVSixth
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Signed multiplicity of a label in the ordered word, evaluated in the test field. -/
def coefficient {I SType D : Type*} [DecidableEq I] [Zero SType] [Field D]
    {S : I → I → SType} {m : ℕ} (w : Word S m) (i : I) : D :=
  ∑ j, if w.val j=i then (weight m j : D) else 0

theorem balance {I F D : Type*} [Fintype I] [DecidableEq I] [Zero F] [Field D]
    (S : I → I → F) (z : I → I → D) (diag : ∀ i, z i i ≠ 0)
    (cover : ∀ i j, i ≠ j → S i j ≠ 0 → z i j = 0) (m : ℕ) (w : Word S m)
    (zero : valSum S z m w=0) (i : I) : coefficient (D:=D) w i=0 := by
  classical
  let a (l : I) : D := coefficient w l
  by_contra nz
  have occurs (l : I) (hl : a l ≠ 0) : ∃ j, w.val j=l := by
    by_contra! no
    exact hl (by simp [a,coefficient,no])
  obtain ⟨j,again⟩ := occurs i nz
  let live := univ.filter (fun v ↦ a (w.val v) ≠ 0)
  have used : j ∈ live := mem_filter.mpr ⟨mem_univ _,again.symm ▸ nz⟩
  obtain ⟨v,hv,largest⟩ := exists_max_image live (key m) ⟨j,used⟩
  have col := congrFun zero (w.val v)
  change (∑ j, weight m j • z (w.val j)) (w.val v) = 0 at col
  simp only [Finset.sum_apply,zsmul_eq_mul] at col
  have grouped : ∑ l, a l * z l (w.val v) = 0 := by
    unfold a coefficient; simp_rw [sum_mul]; rw [sum_comm]
    simpa [ite_mul] using col
  rw [sum_eq_single (w.val v)] at grouped
  · exact (mul_ne_zero (mem_filter.mp hv).2 (diag _)) grouped
  · intro l _ ne
    by_cases al : a l = 0
    · simp [al]
    obtain ⟨u,rfl⟩ := occurs l al
    have inL : u ∈ live := mem_filter.mpr ⟨mem_univ _,al⟩
    rw [cover (w.val u) (w.val v) ne (w.property u v (largest u inL)),mul_zero]
  · simp

/-- In a triangular word over a field every label coefficient of a vanishing sum is zero. -/
theorem terminal {I F D : Type*} [Fintype I] [Zero F] [Field D]
    (S : I → I → F) (z : I → I → D) (diag : ∀ i, z i i ≠ 0)
    (cover : ∀ i j, i ≠ j → S i j ≠ 0 → z i j = 0) (n : ℕ) :
    zeros 0 (valSum S z (n+1)) ≤ Fintype.card I^(2^n) * (2^n)^(2^(n+1)) := by
  classical
  let P := Slot (n+1)
  let X := {f : Slot 0 → Word S (n+1) // alt 0 (fun i ↦ valSum S z (n+1) (f i))=0}
  let word (x : X) := (x.val ()).val
  have inj : Injective word := by
    intro x y e; apply Subtype.ext; funext i; cases i; exact Subtype.ext e
  have twice (x : X) (p : P) : ∃ q, q ≠ p ∧ word x q = word x p := by
    by_contra! singleton
    let u := x.val ()
    have h := balance S z diag cover (n+1) u (by simpa only [alt0] using x.property) (word x p)
    have one : coefficient (D:=D) u (word x p) = (weight (n+1) p : D) := by
      unfold coefficient
      rw [sum_eq_single p]
      · simp [u,word]
      · intro j _ ne; exact ite_eq_right (singleton j ne)
      · simp
    rw [one] at h
    rcases weightUnit (n+1) p with e|e <;> simp [e] at h
  have cod := coding (first (n+1)) (2^n) (by rw [slotCard,pow_succ]; omega) word inj twice
  have same : zeros 0 (valSum S z (n+1)) = Fintype.card X := by
    unfold zeros
    exact congrArg (fun inst : Fintype X ↦ @Fintype.card X inst) (Subsingleton.elim _ _)
  rw [same]
  simpa only [P,slotCard] using cod

theorem dyadicWithTerminal {I T F D : Type*} [Fintype I] [Fintype T] [Field F] [AddCommGroup D]
    (S : I → I → F) (x y : I → T → F) (fac : ∀ i j, S i j=∑ t, x i t*y j t)
    (ds : ∀ i, S i i≠0) (z : I → I → D)
    (n : ℕ) (term : zeros 0 (valSum S z (n+1)) ≤ Fintype.card I^(2^n)*(2^n)^(2^(n+1))) :
    energy (D:=Slot n) z ≤ sharpLoss (Fintype.card T) n*(Fintype.card I)^(2^n) := by
  classical
  let atom (i : I) : Word S 0 := ⟨fun _ ↦ i,fun _ _ _ ↦ ds _⟩
  have inc : zeros (n+1) z≤zeros (n+1) (valSum S z 0) := by
    exact zerosMap z _ atom (fun _ _ e ↦ congrArg (fun u : Word S 0 ↦ u.val ()) e)
      (fun i ↦ by simp only [valSum,alt0,atom]) _
  have a := iterate S x y fac z 0 (n+1)
  let scale := (Fintype.card T)^((2^(n+1)).choose 2)
  have step : zeros (n+1) (valSum S z 0) ≤ scale*zeros 0 (valSum S z (n+1)) := by
    rw [show 0+(n+1)=n+1 by omega] at a
    simpa only [scale,pow_zero,one_pow,one_mul] using a
  apply ((energyToZeros n z).trans (inc.trans step)).trans
  apply (Nat.mul_le_mul_left scale term).trans
  apply le_of_eq
  dsimp only [scale,sharpLoss]; ring

theorem dyadic {I T F D : Type*} [Fintype I] [Fintype T] [Field F] [Field D]
    (S : I → I → F) (x y : I → T → F) (fac : ∀ i j, S i j=∑ t, x i t*y j t)
    (ds : ∀ i, S i i≠0) (z : I → I → D)
    (dz : ∀ i, z i i≠0) (cov : ∀ i j, i≠j → S i j≠0 → z i j=0) (n : ℕ) :
    energy (D:=Slot n) z ≤ sharpLoss (Fintype.card T) n*(Fintype.card I)^(2^n) :=
  dyadicWithTerminal S x y fac ds z n (terminal S z dz cov n)

theorem padDyadic {I D : Type*} [Fintype I] [AddCommGroup D]
    (z : I → I → D) (r n k : ℕ) (le : k≤2^n) (hi : 0<Fintype.card I)
    (full : energy (D:=Slot n) z ≤ sharpLoss r n*(Fintype.card I)^(2^n)) :
    energy (D:=Fin k) z ≤ sharpLoss r n*(Fintype.card I)^k := by
  classical
  let e : Slot n ≃ Fin k ⊕ Fin (2^n-k) := Fintype.equivOfCardEq (by simp; omega)
  have cap := (pad z e).trans full
  rw [Fintype.card_fin] at cap
  have add : k+(2^n-k)=2^n := by omega
  have mul : sharpLoss (r) n*(Fintype.card I)^(2^n) =
      sharpLoss (r) n*(Fintype.card I)^k*(Fintype.card I)^(2^n-k) := by
    rw [mul_assoc,←pow_add,add]
  rw [mul] at cap
  exact Nat.le_of_mul_le_mul_right cap (pow_pos hi _)


theorem arbitraryOrder {I T F D : Type*} [Fintype I] [Fintype T] [Field F] [Field D]
    (S : I → I → F) (x y : I → T → F) (fac : ∀ i j, S i j=∑ t, x i t*y j t)
    (ds : ∀ i, S i i≠0) (z : I → I → D)
    (dz : ∀ i, z i i≠0) (cov : ∀ i j, i≠j → S i j≠0 → z i j=0)
    (n k : ℕ) (le : k≤2^n) (hi : 0<Fintype.card I) :
    energy (D:=Fin k) z ≤ sharpLoss (Fintype.card T) n*(Fintype.card I)^k :=
  padDyadic z _ n k le hi (dyadic S x y fac ds z dz cov n)

theorem matrixEnergy {I F D : Type*} [Fintype I] [Field F] [Field D]
    (U : Matrix I I F) (z : I → I → D) (du : ∀ i, U i i ≠ 0) (dz : ∀ i, z i i ≠ 0)
    (cov : ∀ i j, i ≠ j → U i j ≠ 0 → z i j = 0)
    (n k : ℕ) (hk : k ≤ 2^n) (pos : 0 < Fintype.card I) :
    energy (D := Fin k) z ≤ sharpLoss U.rank n * Fintype.card I ^ k := by
  obtain ⟨x,y,h⟩ := MVFifth.rankFactors U
  simpa using arbitraryOrder U x y h du z dz cov n k hk pos

theorem matrixSize {I F D : Type*} [Fintype I] [Field F] [Field D] [Fintype D]
    (U : Matrix I I F) (Z : Matrix I I D) (du : ∀ i, U i i ≠ 0) (dz : ∀ i, Z i i ≠ 0)
    (cov : ∀ i j, i ≠ j → U i j ≠ 0 → Z i j = 0)
    (n k : ℕ) (hk : k ≤ 2^n) (pos : 0 < Fintype.card I) :
    Fintype.card I ^ k ≤ Fintype.card D ^ Z.rank * sharpLoss U.rank n := by
  obtain ⟨x,y,h⟩ := MVFifth.rankFactors Z
  have a := affineEnergy (P:=Fin k) (fun i ↦ -x i) Z (0 : I → D) (dotHom y)
    (by intro i; funext j; simp [dotHom,h,Finset.sum_neg_distrib])
  simpa using capacity (fun i ↦ -x i) k _ pos (a.trans (matrixEnergy U Z du dz cov n k hk pos))

end
end Ordered
end CrossChar
