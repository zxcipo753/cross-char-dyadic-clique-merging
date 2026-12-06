import SixthCanonical
namespace MVSixth.Witness
open Finset Matrix MVFifth
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
def flag (i j : Fin 20) : Bool := decide (i=j ∨ (i.val<10 ∧ j.val<10 ∧ i.val%5=j.val%5))
private def bits : Fin 20 → ℕ := ![1017793,2978,4964,8936,16880,63550,66653,132251,263447,525839,1024,2976,4960,8928,16864,33758,65565,131099,262167,524303]
private def invBits : Fin 20 → ℕ := ![1016833,2050,4100,8200,16400,63520,66624,132224,263424,525824,1024,980896,913248,777952,507360,1047518,979997,912411,777239,506895]
def tern (i j : Fin 20) : Bool := (bits i).testBit j.val
def raw (i j : Fin 20) : ZMod 6 :=
  3*(!flag i j).toNat + 4*(!tern i j).toNat
def pos (i : Fin 5) : Fin 20 := ⟨i.val,by omega⟩
def neg (i : Fin 5) : Fin 20 := ⟨5+i.val,by omega⟩
theorem canonicalTable : (∀ i, raw i i=0) ∧
    (∀ i j, i≠j → raw i j=1 ∨ raw i j=3 ∨ raw i j=4) := by decide
theorem flagBits : ∀ i j, (1+red2 (raw i j))=((flag i j).toNat:B₂) ∧
    (1-red3 (raw i j))=((tern i j).toNat:B₃) := by decide
theorem rawRealization (i j : Fin 20) :
    MVSixth.inner6 raw (fun j l ↦ if l=j then 1 else 0) i j=raw i j := by
  classical simp [MVSixth.inner6]
theorem marks : ∀ i : Fin 5, flag (neg i) (pos i)=true ∧ flag (pos i) (neg i)=true := by decide
theorem collision : ∀ j : Fin 20, (∑ i : Fin 5, ((tern (pos i) j).toNat : B₃)) =
    ∑ i : Fin 5, ((tern (neg i) j).toNat : B₃) := by decide
theorem pivots : ∀ i : Fin 5,
    (∑ t : Fin 5,(tern (pos t) (pos i)).toNat)=1 ∧
    (∑ t : Fin 5,(tern (neg t) (pos i)).toNat)=4 ∧
    (∑ t : Fin 5,(tern (pos t) (neg i)).toNat)=4 ∧
    (∑ t : Fin 5,(tern (neg t) (neg i)).toNat)=1 := by decide
private def mat : Matrix (Fin 20) (Fin 20) B₂ := fun i j ↦ (tern i j).toNat
private def inv : Matrix (Fin 20) (Fin 20) B₂ := fun i j ↦ ((invBits i).testBit j.val).toNat
theorem independent : LinearIndependent B₂ (fun i j ↦ ((tern i j).toNat : B₂)) := by
  have prod : mat*inv=1 := by decide
  exact Matrix.linearIndependent_row_iff_isUnit.mpr (isUnit_iff_exists_inv.mpr ⟨inv,prod⟩)
#print axioms canonicalTable
#print axioms flagBits
#print axioms rawRealization
#print axioms marks
#print axioms collision
#print axioms pivots
#print axioms independent
end MVSixth.Witness
