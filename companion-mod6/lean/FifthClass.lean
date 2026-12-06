import FifthCount
namespace MVFifth
open Finset Function
abbrev Six (I : Type*) := Fin 6 → I
abbrev Three (I : Type*) := Fin 3 → I
def slots {I : Type*} (x : Six I) : Fin 4 → I := ![x 1,x 2,x 4,x 5]
def rest {I : Type*} (r : Fin 4) (x : Fin 4 → I) : Three I :=
  ![![x 1,x 2,x 3], ![x 0,x 2,x 3], ![x 0,x 1,x 3], ![x 0,x 1,x 2]] r
def pos (r : Fin 4) := decide (r.val<2)
def hitSum {I J : Type*} (V : I → J → Bool) (x : Six I) : Prop :=
  ∀ q, ((V (x 0) q).toNat : B₃) + (V (x 1) q).toNat + (V (x 2) q).toNat =
    ((V (x 3) q).toNat : B₃) + (V (x 4) q).toNat + (V (x 5) q).toNat
def remKey {I J : Type*} (V : I → J → Bool) (r : Fin 4) (z : Three I) (q : J) : B₃ :=
  if pos r then ((V (z 1) q).toNat : B₃)+(V (z 2) q).toNat-(V (z 0) q).toNat
  else ((V (z 2) q).toNat : B₃)-(V (z 0) q).toNat-(V (z 1) q).toNat

theorem remEq {I J : Type*} (V : I → J → Bool) (r : Fin 4) (x : Six I)
    (h : hitSum V x) (q : J) :
    remKey V r (rest r (slots x)) q = ((V (x 0) q).toNat : B₃)-(V (x 3) q).toNat+
      signedBit (pos r) (V (slots x r) q) := by
  have z := h q
  fin_cases r <;> simp [remKey,rest,slots,pos,signedBit,Matrix.cons_val] <;> linear_combination -z

theorem recoverSix {I : Type*} (r : Fin 4) (x y : Six I) (h₀ : x 0=y 0) (h₃ : x 3=y 3)
    (hk : slots x r=slots y r) (hr : rest r (slots x)=rest r (slots y)) : x=y := by
  have e0 := congrFun hr 0
  have e1 := congrFun hr 1
  have e2 := congrFun hr 2
  funext i
  fin_cases r <;> fin_cases i <;> simp_all [slots,rest,Matrix.cons_val]

theorem markedChoice {I J : Type*} (U : I → I → Bool) (V : I → J → Bool) (col : I → J)
    (dg : ∀ i, V i (col i)=true) (cover : ∀ i q, i≠q → (U i q && V i (col q)) = false)
    (x : Six I) (ne : Injective x) (h : hitSum V x) (mark : U (x 3) (x 0)=true) :
    ∃ r, forbidden (pos r) (U (slots x r) (x 0)) (V (slots x r) (col (x 0))) := by
  let q := col (x 0)
  have clean (i : Fin 6) (hi : i≠0) := cover (x i) (x 0) (ne.ne hi)
  have j0 := clean 3 (by decide)
  simp only [mark, Bool.true_and] at j0
  have eqn := h q
  simp only [q,dg,j0,Bool.toNat_true,Bool.toNat_false,Nat.cast_one,Nat.cast_zero,zero_add] at eqn
  rcases chooseThird _ _ _ _ _ _ _ _ (clean 1 (by decide)) (clean 2 (by decide))
      (clean 4 (by decide)) (clean 5 (by decide)) eqn with a|b|c|d
  · exact ⟨0,a⟩
  · exact ⟨1,b⟩
  · exact ⟨2,c⟩
  · exact ⟨3,d⟩

/-- The full bound on directed, six-distinct ordered collisions in a class. -/
theorem markedCount {X I J T : Type*} [Fintype X] [Fintype I] [Fintype T]
    (U : I → I → Bool) (V : I → J → Bool) (col : I → J)
    (du : ∀ i, U i i=true) (dv : ∀ i, V i (col i)=true)
    (cover : ∀ i q, i≠q → (U i q && V i (col q)) = false)
    (ind : LinearIndependent B₂ (fun i q ↦ ((V i q).toNat : B₂)))
    (co : I → Bool → T → B₂) (w : I → T → B₂)
    (forms : ∀ i f q, flag (U i q) f=∑ t, co i f t*w q t)
    (x : X → Six I) (xi : Injective x) (ne : ∀ t, Injective (x t)) (eqn : ∀ t, hitSum V (x t))
    (mark : ∀ t, U (x t 3) (x t 0)=true) :
    Fintype.card X ≤ 48*(Fintype.card T)^3*(Fintype.card I)^3 := by
  classical
  have ex (t : X) := markedChoice U V col dv cover (x t) (ne t) (eqn t) (mark t)
  let choose (t : X) := Classical.choose (ex t)
  have chosen (t : X) : forbidden (pos (choose t)) (U (slots (x t) (choose t)) (x t 0))
      (V (slots (x t) (choose t)) (col (x t 0))) := Classical.choose_spec (ex t)
  let encode (t : X) : Fin 4 × Bool × Three I :=
    (choose t,U (slots (x t) (choose t)) (x t 0),rest (choose t) (slots (x t)))
  have per (z : Fin 4 × Bool × Three I) : Fintype.card {t // encode t=z} ≤ 6*(Fintype.card T)^3 := by
    let Y := {t // encode t=z}
    let r := z.1
    let f := z.2.1
    have code (t : Y) : choose t.val=r ∧ U (slots (x t.val) r) (x t.val 0)=f ∧
        rest r (slots (x t.val))=z.2.2 := by
      have a := congrArg Prod.fst t.property
      have b := congrArg (fun c : Fin 4 × Bool × Three I ↦ c.2.1) t.property
      have c := congrArg (fun c : Fin 4 × Bool × Three I ↦ c.2.2) t.property
      change choose t.val=r at a
      exact ⟨a,by simpa only [encode,a] using b,by simpa only [encode,a] using c⟩
    let p (t : Y) := x t.val 0
    let j (t : Y) := x t.val 3
    let k (t : Y) := slots (x t.val) r
    apply certifiedFibre U V col du cover ind co w forms (pos r) f p j k (remKey V r z.2.2)
    · intro t l e
      apply Subtype.ext
      apply xi
      exact recoverSix r _ _ (congrArg Prod.fst e)
        (congrArg (fun c : I × I × I ↦ c.2.1) e) (congrArg (fun c : I × I × I ↦ c.2.2) e)
        ((code t).2.2.trans (code l).2.2.symm)
    · intro t
      change x t.val 3 ≠ slots (x t.val) r
      generalize er : r = r'
      fin_cases r' <;> apply (ne t.val).ne <;> decide
    · intro t; exact ⟨mark t.val,(code t).2.1⟩
    · intro t q
      rw [← (code t).2.2]
      exact remEq V r (x t.val) (eqn t.val) q
    · intro t e he
      have fo := chosen t.val
      rw [(code t).1, (code t).2.1] at fo
      rw [← (code t).2.2, remEq V r (x t.val) (eqn t.val) (col (p t))]
      have hz := cover (j t) (p t) ((ne t.val).ne (by decide : (3:Fin 6)≠0))
      rw [mark t.val] at hz
      have vz : V (j t) (col (p t))=false := by simpa using hz
      change ((V (p t) (col (p t))).toNat : B₃) - (V (j t) (col (p t))).toNat +
        signedBit (pos r) (V (k t) (col (p t))) ≠ signedBit (pos r) e
      simpa only [dv,vz,Bool.toNat_true,Bool.toNat_false,Nat.cast_one,Nat.cast_zero,sub_zero]
        using (show (1:B₃) - 0 + signedBit (pos r) (V (k t) (col (p t))) ≠ signedBit (pos r) e
          from by simpa using fo e he)
  have count := fibreCount encode _ per
  simp only [Three,Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,Fintype.card_fin] at count
  convert count using 1; ring

#print axioms markedCount
end MVFifth
