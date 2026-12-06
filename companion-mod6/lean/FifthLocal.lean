import Fourth
import ModSixData

namespace MVFifth
open Finset
def signedBit (plus b : Bool) : B₃ := if plus then (b.toNat : B₃) else -(b.toNat : B₃)
def forbidden (pos flag val : Bool) : Prop :=
  ∀ e : Bool, (flag && e) = false → (1 + signedBit pos val : B₃) ≠ signedBit pos e
instance (s f v : Bool) : Decidable (forbidden s f v) := by unfold forbidden; infer_instance

/-- At a positive pivot with a marked negative neighbour, one of the four
other slots has a signed ternary value forbidden at an outside pivot. -/
theorem chooseThird : ∀ f g h i a b c d : Bool,
    (f && a) = false → (g && b) = false → (h && c) = false → (i && d) = false →
    (1 + (a.toNat : B₃) + b.toNat = (c.toNat : B₃) + d.toNat) →
    forbidden true f a ∨ forbidden true g b ∨ forbidden false h c ∨ forbidden false i d := by
  decide

/-- A certified signature cannot be observed away from the three labels,
since a flag forces the corresponding entry to vanish off its diagonal. -/
theorem certificateSupport {I : Type*} (U V : I → I → Bool)
    (cover : ∀ i j, i ≠ j → (U i j && V i j) = false)
    (p j k q : I) (s f : Bool) (key : I → B₃)
    (rep : ∀ t, key t = (V p t).toNat - (V j t).toNat + signedBit s (V k t))
    (sep : ∀ e : Bool, (f && e) = false → key q ≠ signedBit s e)
    (hit : U p q = true ∧ U j q = true ∧ U k q = f) :
    q=p ∨ q=j ∨ q=k := by
  by_contra! bad
  obtain ⟨hp,hj,hk⟩ := bad
  have zp := cover p q (Ne.symm hp)
  have zj := cover j q (Ne.symm hj)
  have zk := cover k q (Ne.symm hk)
  rw [hit.1] at zp
  rw [hit.2.1] at zj
  rw [hit.2.2] at zk
  have bp : V p q = false := by simpa using zp
  have bj : V j q = false := by simpa using zj
  apply sep (V k q) zk
  simp [rep, bp, bj]

theorem signedPairParity : ∀ s t a b c d : Bool,
    signedBit s a + signedBit t b = signedBit s c + signedBit t d →
    ((a.toNat : B₂) + b.toNat = (c.toNat : B₂) + d.toNat) := by decide

/-- Unique support of a binary sum of two distinct independent labels. -/
theorem pairAlternatives {I W : Type*} [Fintype I] [AddCommGroup W] [Module B₂ W]
    (v : I → W) (ind : LinearIndependent B₂ v) (i j k l : I) (ne : i ≠ j)
    (eqn : v i+v j=v k+v l) : (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  classical
  let δ (t u : I) : B₂ := if u=t then 1 else 0
  have ds (t : I) : ∑ u, δ t u • v u = v t := by simp [δ,ite_smul]
  have both (t w : I) : ∑ u, (δ t u + δ w u) • v u = v t + v w := by
    simp only [add_smul, sum_add_distrib, ds]
  have eqc := MVFourth.pivotInjective v ind (fun u ↦ δ i u+δ j u) (fun u ↦ δ k u+δ l u)
    (by simpa only [both] using eqn)
  have inPair (t : I) (hh : t=i ∨ t=j) : t=k ∨ t=l := by
    by_contra! bad
    have z := congrFun eqc t
    rcases hh with rfl|rfl
    · simp [δ,ne, bad.1, bad.2] at z
    · simp [δ,Ne.symm ne, bad.1, bad.2] at z
  rcases inPair i (Or.inl rfl) with hi|hi <;> rcases inPair j (Or.inr rfl) with hj|hj
  · exact False.elim (ne (hi.trans hj.symm))
  · exact Or.inl ⟨hi,hj⟩
  · exact Or.inr ⟨hi,hj⟩
  · exact False.elim (ne (hi.trans hj.symm))

theorem signedPairUnique {I J : Type*} [Fintype I] (v : I → J → Bool)
    (ind : LinearIndependent B₂ (fun i j ↦ ((v i j).toNat : B₂)))
    (s t : Bool) (i j k l : I) (ne : i ≠ j)
    (key : ∀ q, signedBit s (v i q) + signedBit t (v j q) =
      signedBit s (v k q) + signedBit t (v l q)) :
    (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  apply pairAlternatives _ ind _ _ _ _ ne
  funext q
  exact signedPairParity _ _ _ _ _ _ (key q)

theorem twiceBitInjective : ∀ b c : Bool, (b.toNat : B₃)+b.toNat=(c.toNat : B₃)+c.toNat → b=c := by decide

/-- For any order the column mask is controlled by multiplicity parity. -/
theorem oddWrap (p q t : ℤ) (rel : p-q=3*t) : (p+q)%2=t%2 := by omega

/-- Complement the negative slots; their weight lies in one residue class.
Leaving at most two unobserved determines the total weight exactly. -/
theorem twoMissing (seen x y k : ℕ) (hx : x ≤ 2) (hy : y ≤ 2)
    (h₁ : (seen+x)%3=k%3) (h₂ : (seen+y)%3=k%3) : x=y := by omega

theorem threeMissing (k : ℕ) (hk : 3≤k) :
    k ≤ 2*k-3 ∧ (k+3)%3=k%3 ∧ (k+3)%2≠k%2 := by omega

theorem smallWrap (p q k t : ℤ) (hp : 0≤p ∧ p≤k) (hq : 0≤q ∧ q≤k)
    (hk : k≤5) (h : p-q=3*t) : t= -1 ∨ t=0 ∨ t=1 := by omega

#print axioms chooseThird
#print axioms certificateSupport
#print axioms signedPairUnique
#print axioms oddWrap
#print axioms twoMissing
#print axioms threeMissing
#print axioms smallWrap
end MVFifth
