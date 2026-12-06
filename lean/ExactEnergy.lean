import OrderedEnergy

namespace CrossChar.Ordered
open Finset Function MVSixth
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The standard basis detects congruence of the signed multiplicities separately for each label. -/
def basisRow (D : Type*) [Field D] {I : Type*} [DecidableEq I] (i j : I) : D := if i=j then 1 else 0

theorem basisTerminal {I F D : Type*} [Fintype I] [DecidableEq I] [Zero F] [Field D]
    (S : I → I → F) (z : I → I → D) (diag : ∀ i, z i i ≠ 0)
    (cover : ∀ i j, i ≠ j → S i j ≠ 0 → z i j = 0) (m : ℕ) :
    zeros 0 (valSum S z m) ≤ zeros m (basisRow D (I:=I)) := by
  classical
  let A := {f : Slot 0 → Word S m // alt 0 (fun i ↦ valSum S z m (f i))=0}
  let B := {f : Slot m → I // alt m (fun j ↦ basisRow D (f j))=0}
  let toWord (x : A) : B := ⟨(x.val ()).val,by
    funext l
    have h := balance S z diag cover m (x.val ()) (by simpa only [alt0] using x.property) l
    simpa [coefficient,alt,basisRow,Pi.smul_apply,zsmul_eq_mul,mul_ite] using h⟩
  have inj : Injective toWord := by
    intro x y h; apply Subtype.ext; funext i; cases i
    exact Subtype.ext (congrArg (fun u : B ↦ u.val) h)
  simpa only [zeros,A,B,← Nat.card_eq_fintype_card] using Fintype.card_le_of_injective toWord inj

/-- Exact characteristic-dependent terminal factor at every dyadic order. -/
theorem basisMoment {I F D : Type*} [Fintype I] [DecidableEq I] [Field F] [Field D]
    (U : Matrix I I F) (z : I → I → D) (du : ∀ i, U i i ≠ 0) (dz : ∀ i, z i i ≠ 0)
    (co : ∀ i j, i ≠ j → U i j ≠ 0 → z i j = 0) (n : ℕ) :
    energy (D:=Slot n) z ≤ U.rank^((2^(n+1)).choose 2) * zeros (n+1) (basisRow D (I:=I)) := by
  classical
  obtain ⟨x,y,f⟩ := MVFifth.rankFactors U
  let S : I → I → F := fun i j ↦ U i j
  let atom (i : I) : Word S 0 := ⟨fun _ ↦ i,fun _ _ _ ↦ du _⟩
  have inc : zeros (n+1) z ≤ zeros (n+1) (valSum S z 0) :=
    zerosMap z _ atom (fun _ _ e ↦ congrArg (fun v : Word S 0 ↦ v.val ()) e)
      (fun i ↦ by simp only [valSum,alt0,atom]) _
  have it := iterate S x y f z 0 (n+1)
  have stage : zeros (n+1) (valSum S z 0) ≤ U.rank^((2^(n+1)).choose 2)*zeros 0 (valSum S z (n+1)) := by
    rw [Nat.zero_add] at it
    simpa only [Fintype.card_fin,pow_zero,one_pow,one_mul] using it
  exact (energyToZeros n z).trans (inc.trans (stage.trans
    (Nat.mul_le_mul_left _ (basisTerminal S z dz co (n+1)))))

theorem energyZerosEq {I G : Type*} [Fintype I] [AddCommGroup G] (n : ℕ) (z : I → G) :
    energy (D:=Slot n) z = zeros (n+1) z := by
  classical
  apply le_antisymm (energyToZeros n z)
  let parts (w : Slot (n+1) → I) : (Slot n → I) × (Slot n → I) :=
    (fun i ↦ if weight n i = 1 then w (Sum.inl i) else w (Sum.inr i),
     fun i ↦ if weight n i = 1 then w (Sum.inr i) else w (Sum.inl i))
  have eqn (w : Slot (n+1) → I) :
      alt (n+1) (fun i ↦ z (w i)) = (∑ i, z ((parts w).1 i)) - ∑ i, z ((parts w).2 i) := by
    rw [altSucc,←altSub,←sum_sub_distrib]
    unfold alt
    apply sum_congr rfl; intro i _
    rcases weightUnit n i with e|e <;> simp [parts,e]
  let split (w : {f : Slot (n+1) → I // alt (n+1) (fun i ↦ z (f i))=0}) :
      {t : (Slot n → I) × (Slot n → I) // (∑ i,z (t.1 i))=∑ i,z (t.2 i)} :=
    ⟨parts w.val,sub_eq_zero.mp ((eqn w.val).symm.trans w.property)⟩
  apply Fintype.card_le_of_injective split
  intro a b h
  have left := congrArg (fun v ↦ (Subtype.val v).1) h
  have right := congrArg (fun v ↦ (Subtype.val v).2) h
  apply Subtype.ext; funext i; rcases i with i|i <;>
    have l := congrFun left i <;> have r := congrFun right i <;>
    by_cases e : weight n i=1 <;> simp [split,parts,e] at l r <;> assumption

theorem basisAll {I F D : Type*} [Fintype I] [DecidableEq I] [Field F] [Field D]
    (U : Matrix I I F) (z : I → I → D) (du : ∀ i, U i i ≠ 0) (dz : ∀ i, z i i ≠ 0)
    (co : ∀ i j, i ≠ j → U i j ≠ 0 → z i j = 0) (n k : ℕ) (hk : k≤2^n) :
    energy (D:=Fin k) z * Fintype.card I^(2^n-k) ≤
      U.rank^((2^(n+1)).choose 2) * energy (D:=Slot n) (basisRow D (I:=I)) := by
  classical
  let e : Slot n ≃ Fin k ⊕ Fin (2^n-k) := Fintype.equivOfCardEq (by simp; omega)
  have padded := (pad z e).trans (basisMoment U z du dz co n)
  rw [← energyZerosEq n (basisRow D (I:=I))] at padded
  simpa only [Fintype.card_fin] using padded

end
end CrossChar.Ordered
