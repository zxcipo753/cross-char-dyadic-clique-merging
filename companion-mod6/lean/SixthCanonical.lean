import SixthFlags
import FifthCRT
import FifthIntrinsic
namespace MVSixth
open Finset Function Matrix
open MVFifth (B₂ B₃ red2 red3)
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Low ranks are measured on the two actual tables. Any factorization of the
affine evaluation may be used, including a minimal-rank one. -/
theorem rankSize {I F D : Type*} [Fintype I] [Field F] [Field D] [Fintype D]
    (U : Matrix I I F) (B : Matrix I I D) (du : ∀ i, U i i≠0) (db : ∀ i, B i i=0)
    (cover : ∀ i j, i≠j → U i j≠0 → B i j=1) (n k : ℕ) (le : k≤2^n) (hi : 0<Fintype.card I) :
    (Fintype.card I)^k ≤ (Fintype.card D)^B.rank * loss (U.rank^2) n := by
  classical
  obtain ⟨x,y,fac⟩ := MVFifth.rankFactors U
  obtain ⟨g,w,ev⟩ := MVFifth.rankFactors B
  let v (i j : I) := 1-B i j
  have upper := directed U x y fac du v (fun i ↦ by simp [v,db])
    (fun i j ne h ↦ by simp [v,cover i j ne h]) n k le hi
  rw [Fintype.card_fin] at upper
  have tr := affineEnergy (P:=Fin k) g v (1 : I→D) (dotHom w)
    (fun i ↦ by funext j; exact congrArg (fun t:D ↦ 1-t) (ev i j))
  have size := capacity g k _ hi (tr.trans upper)
  simpa only [Fintype.card_fun,Fintype.card_fin] using size

def inner6 {I : Type*} {d : ℕ} (u v : I → Fin d → ZMod 6) (i j : I) : ZMod 6 :=
  ∑ l,u i l*v j l

def test3 {I : Type*} {d : ℕ} (u v : I → Fin d → ZMod 6) (i j : I) : B₃ :=
  1-red3 (inner6 u v i j)

def flag2 {I : Type*} {d : ℕ} (u v : I → Fin d → ZMod 6) (i j : I) : B₂ :=
  1+red2 (inner6 u v i j)

theorem residueCover : ∀ t:ZMod 6, (t=1 ∨ t=3 ∨ t=4) → 1+red2 t≠0 → 1-red3 t=0 := by decide

/-- All paired-mark counts, ordinary test and raw energies, and the finite size
bound, starting from the two mod-six vector lists. -/
theorem canonical {I : Type*} [Fintype I] (d : ℕ) (u v : I → Fin d → ZMod 6)
    (diag : ∀ i, inner6 u v i i=0)
    (off : ∀ i j, i≠j → inner6 u v i j=1 ∨ inner6 u v i j=3 ∨ inner6 u v i j=4)
    (n k : ℕ) (le : k≤2^n) (hi : 0<Fintype.card I) :
    let K := Fintype.card I
    let C := loss ((d+1)^2) n
    (marked (P:=Fin k) (test3 u v) (fun i j ↦ flag2 u v i j≠0) ≤ C*K^k) ∧
    (energy (D:=Fin k) (test3 u v) ≤ C*K^k) ∧
    (energy (D:=Fin k) (fun i l ↦ red3 (u i l)) ≤ C*K^k) ∧ K^k ≤ 3^d*C := by
  classical
  let x (i : I) := Option.elim' (1:B₂) (fun l ↦ red2 (u i l))
  let y (i : I) := Option.elim' (1:B₂) (fun l ↦ red2 (v i l))
  have f (i j : I) : flag2 u v i j=∑ t,x i t*y j t := by
    simp [flag2,inner6,x,y,Fintype.sum_option,map_sum,map_mul]
  have upper := directed (flag2 u v) x y f (fun i ↦ by simp [flag2,diag]) (test3 u v)
    (fun i ↦ by simp [test3,diag]) (fun i j ne ↦ residueCover _ (off i j ne)) n k le hi
  rw [Fintype.card_option,Fintype.card_fin] at upper
  have tr := affineEnergy (P:=Fin k) (fun i l ↦ red3 (u i l)) (test3 u v) (1 : I→B₃)
    (dotHom (fun i l ↦ red3 (v i l))) (fun i ↦ by
      funext j
      simp [test3,inner6,dotHom,map_sum,map_mul])
  have raw := tr.trans upper
  have sz := capacity (fun i l ↦ red3 (u i l)) k _ hi raw
  refine ⟨(markedLe _ _).trans upper,upper,raw,?_⟩
  simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using sz

#print axioms rankSize
#print axioms canonical
end
end MVSixth
