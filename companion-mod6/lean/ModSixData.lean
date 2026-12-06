module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace MVFifth
abbrev B₂ := ZMod 2
abbrev B₃ := ZMod 3

def red2 : ZMod 6 →+* B₂ := ZMod.castHom (by decide : 2 ∣ 6) B₂
def red3 : ZMod 6 →+* B₃ := ZMod.castHom (by decide : 3 ∣ 6) B₃
end MVFifth

namespace MVSixth
def inner6 {I : Type*} {d : ℕ} (u v : I → Fin d → ZMod 6) (i j : I) : ZMod 6 :=
  ∑ l,u i l*v j l
end MVSixth
