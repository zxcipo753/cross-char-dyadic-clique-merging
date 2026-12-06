import SharpLog

namespace CrossChar
open Finset Matrix MVSixth
noncomputable section
attribute [local instance] Classical.propDecidable

def inner {I R : Type*} [CommSemiring R] {d : ℕ} (u v : I → Fin d → R) (i j : I) : R :=
  ∑ t, u i t * v j t

def primeWidth (d p : ℕ) := 1 + Nat.multichoose d (p-1)

theorem rankOfFeatures {I J T F : Type*} [Fintype I] [Fintype J] [Fintype T] [Field F]
    (U : Matrix I J F) (x : I → T → F) (y : J → T → F)
    (h : ∀ i j, U i j = ∑ t, x i t * y j t) : U.rank ≤ Fintype.card T := by
  classical
  let X : Matrix I T F := x
  let Y : Matrix T J F := fun t j ↦ y j t
  have eqn : U = X*Y := by ext i j; exact h i j
  rw [eqn]
  exact (Matrix.rank_mul_le_left _ _).trans X.rank_le_card_width

theorem primeFlagRank {I F : Type*} [Fintype I] [Field F] {d : ℕ}
    (u v : I → Fin d → F) (s : ℕ) :
    (Matrix.of fun i j ↦ 1 - (inner u v i j)^s).rank ≤ 1 + Nat.multichoose d s := by
  classical
  let T := Sym (Fin d) s
  let x (i : I) : Option T → F := Option.elim' 1 (fun a ↦
    -(a.val.countPerms : F) * (a.val.map (u i)).prod)
  let y (j : I) : Option T → F := Option.elim' 1 (fun a ↦ (a.val.map (v j)).prod)
  have h (i j : I) : 1 - (inner u v i j)^s = ∑ t, x i t*y j t := by
    rw [Fintype.sum_option, inner, Finset.sum_pow, Finset.sym_univ]
    simp only [x,y,Option.elim',one_mul,Multiset.prod_map_mul,neg_mul,mul_assoc,
      Finset.sum_neg_distrib,sub_eq_add_neg]
    congr 2
  have a := rankOfFeatures (Matrix.of fun i j ↦ 1-(inner u v i j)^s) x y h
  simpa [T,Sym.card_sym_eq_multichoose,Nat.add_comm] using a

abbrev reduce {m b : ℕ} (hb : b ∣ m) := ZMod.castHom hb (ZMod b)

theorem jointZero {a b : ℕ} [NeZero (a*b)] (cop : a.Coprime b) (x : ZMod (a*b))
    (ha : reduce (dvd_mul_right a b) x = 0) (hb : reduce (dvd_mul_left b a) x = 0) : x = 0 := by
  rw [reduce,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff] at ha hb
  rw [← x.natCast_zmod_val, ZMod.natCast_eq_zero_iff]
  exact cop.mul_dvd_of_dvd_of_dvd ha hb

/-- The modulus can be given in either order. The exceptional value may depend on the column. -/
theorem primeFibreSize {I : Type*} [Fintype I] {m p q d : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ∣ m) (hq : q ∣ m) (u v : I → Fin d → ZMod m) (c : I → ZMod q)
    (diag : ∀ i, inner u v i i = 0) (hc : ∀ j, c j ≠ 0)
    (cov : ∀ i j, i ≠ j → reduce hp (inner u v i j) = 0 → reduce hq (inner u v i j) = c j)
    (n k : ℕ) (hk : k ≤ 2^n) (pos : 0 < Fintype.card I) :
    Fintype.card I^k ≤ q^d * sharpLoss (primeWidth d p) n := by
  let a (i : I) (l : Fin d) := reduce hp (u i l)
  let b (j : I) (l : Fin d) := reduce hp (v j l)
  let w (i : I) (l : Fin d) := reduce hq (u i l)
  let y (j : I) (l : Fin d) := reduce hq (v j l)
  let U := Matrix.of fun i j ↦ 1 - (inner a b i j)^(p-1)
  let z (i j : I) := c j - reduce hq (inner u v i j)
  have ev (i j : I) : inner a b i j = reduce hp (inner u v i j) := by simp only [inner,a,b,map_sum,map_mul]
  have pp : p-1 ≠ 0 := by have h := (Fact.out : p.Prime).two_le; omega
  have du (i : I) : U i i ≠ 0 := by simp [U,ev,diag,zero_pow pp]
  have dz (i : I) : z i i ≠ 0 := by simp [z,diag,hc]
  have cv (i j : I) (ne : i ≠ j) (live : U i j ≠ 0) : z i j = 0 := by
    have h : reduce hp (inner u v i j) = 0 := by
      by_contra nz
      exact live (by simp only [U,Matrix.of_apply,ev,ZMod.pow_card_sub_one_eq_one nz,sub_self])
    exact sub_eq_zero.mpr (cov i j ne h).symm
  have sz := orderedAffineSize U w (dotHom y) c z (by
    intro i; funext j; simp only [z,w,y,dotHom,inner,map_sum,map_mul,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.sub_apply]) du dz cv n k hk pos
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card] at sz
  exact sz.trans (Nat.mul_le_mul_left _ (sharpLossMono (primeFlagRank a b _) n))

theorem pqSize {I : Type*} [Fintype I] {p q d : ℕ} [Fact p.Prime] [Fact q.Prime]
    (ne : p ≠ q) (S : Finset (ZMod (p*q))) (nz : 0 ∉ S)
    (one : (S.filter (fun x ↦ reduce (dvd_mul_right p q) x = 0)).card ≤ 1)
    (u v : I → Fin d → ZMod (p*q)) (diag : ∀ i, inner u v i i = 0)
    (off : ∀ i j, i ≠ j → inner u v i j ∈ S)
    (n k : ℕ) (hk : k ≤ 2^n) (pos : 0 < Fintype.card I) :
    Fintype.card I^k ≤ q^d * sharpLoss (primeWidth d p) n := by
  classical
  let E := S.filter (fun x ↦ reduce (dvd_mul_right p q) x = 0)
  have cop := (Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr ne
  by_cases h : E.Nonempty
  · obtain ⟨a,ha⟩ := h
    have pair := Finset.mem_filter.mp ha
    have hn : reduce (dvd_mul_left q p) a ≠ 0 := fun az ↦ nz (jointZero cop a pair.2 az ▸ pair.1)
    apply primeFibreSize (dvd_mul_right p q) (dvd_mul_left q p) u v (fun _ ↦ _) diag (fun _ ↦ hn) _ n k hk pos
    intro i j ij h0
    exact congrArg (reduce (dvd_mul_left q p)) ((Finset.card_le_one.mp one) _ (mem_filter.mpr ⟨off i j ij,h0⟩) _ ha)
  · apply primeFibreSize (dvd_mul_right p q) (dvd_mul_left q p) u v (fun _ ↦ 1) diag (fun _ ↦ one_ne_zero) _ n k hk pos
    intro i j ij h0
    exact (h ⟨_,mem_filter.mpr ⟨off i j ij,h0⟩⟩).elim

theorem pqLog {I : Type*} [Fintype I] {p q d : ℕ} [Fact p.Prime] [Fact q.Prime]
    (ne : p ≠ q) (S : Finset (ZMod (p*q))) (nz : 0 ∉ S)
    (one : (S.filter (fun x ↦ reduce (dvd_mul_right p q) x = 0)).card ≤ 1)
    (u v : I → Fin d → ZMod (p*q)) (diag : ∀ i, inner u v i i = 0)
    (off : ∀ i j, i ≠ j → inner u v i j ∈ S) :
    (Nat.log 2 (Fintype.card I))^2 ≤ 14 * max (Nat.clog 2 q * d) (bits (primeWidth d p)) * bits (primeWidth d p) := by
  by_cases e : Fintype.card I = 0
  · simp [e]
  apply capLog14; intro n
  apply (pqSize ne S nz one u v diag off n _ le_rfl (Nat.pos_of_ne_zero e)).trans
  apply Nat.mul_le_mul_right
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

theorem twoPrimeSize {I : Type*} [Fintype I] {d p : ℕ} [Fact p.Prime]
    (odd : p ≠ 2) (u v : I → Fin d → ZMod (2*p)) (diag : ∀ i, inner u v i i = 0)
    (off : ∀ i j, i ≠ j → inner u v i j ≠ 0)
    (n k : ℕ) (hk : k ≤ 2^n) (pos : 0 < Fintype.card I) :
    Fintype.card I^k ≤ 2^d * sharpLoss (primeWidth d p) n := by
  apply primeFibreSize (dvd_mul_left p 2) (dvd_mul_right 2 p) u v (fun _ ↦ 1) diag (fun _ ↦ one_ne_zero) _ n k hk pos
  intro i j ij h
  have nz : reduce (dvd_mul_right 2 p) (inner u v i j) ≠ 0 :=
    fun e ↦ off i j ij (jointZero ((Nat.coprime_primes Nat.prime_two Fact.out).mpr (Ne.symm odd)) _ e h)
  exact (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ nz

theorem twoPrimeLog {I : Type*} [Fintype I] {d p : ℕ} [Fact p.Prime]
    (odd : p ≠ 2) (u v : I → Fin d → ZMod (2*p)) (diag : ∀ i, inner u v i i = 0)
    (off : ∀ i j, i ≠ j → inner u v i j ≠ 0) :
    (Nat.log 2 (Fintype.card I))^2 ≤ 14 * max d (bits (primeWidth d p)) * bits (primeWidth d p) := by
  by_cases e : Fintype.card I = 0
  · simp [e]
  exact capLog14 _ _ _ (fun n ↦ twoPrimeSize odd u v diag off n _ le_rfl (Nat.pos_of_ne_zero e))

theorem sixLog {I : Type*} [Fintype I] {d : ℕ} (u v : I → Fin d → ZMod 6)
    (diag : ∀ i, inner u v i i = 0) (off : ∀ i j, i ≠ j → inner u v i j ≠ 0) :
    (Nat.log 2 (Fintype.card I))^2 ≤ 14 * max d (bits (primeWidth d 3)) * bits (primeWidth d 3) :=
  twoPrimeLog (p:=3) (by decide) u v diag off

end
end CrossChar
