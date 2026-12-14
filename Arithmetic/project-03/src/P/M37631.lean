module
public import P.M53251

@[expose] public section

noncomputable section
namespace w439130.v447140.w851393
open MvPolynomial

namespace w567037

theorem w987510 {α : Type*} (f : α → α) (n : ℕ) (x : α) : f^[n + 1] x = f (f^[n] x) :=
  Function.iterate_succ_apply' f n x

theorem w017977 {α : Type*} (f : α → α) (n : ℕ) (x : α) : f^[n + 1] x = f^[n] (f x) :=
  Function.iterate_succ_apply f n x

theorem v520641 {R : Type*} [CommRing R] (d : R → R) (w081924 : ∀ x y, d (x + y) = d x + d y) (n : ℕ)
    (x y : R) : d^[n] (x + y) = d^[n] x + d^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [w987510, ih, w081924, w987510, w987510]

theorem v349721 {R : Type*} [CommRing R] (d : R → R) (w081924 : ∀ x y, d (x + y) = d x + d y)
    (hmul : ∀ x y, d (x * y) = d x * y + x * d y) (n : ℕ) (x y : R) :
    d^[n] (x * y) = ∑ w842588 ∈ Finset.HasAntidiagonal.antidiagonal n, n.choose w842588.1 • (d^[w842588.1] x * d^[w842588.2] y) := by
  have hsum : ∀ (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → R), d (∑ i ∈ s, F i) = ∑ i ∈ s, d (F i) :=
    fun s F => map_sum (AddMonoidHom.mk' d w081924) F s
  have w239453 : ∀ (k : ℕ) (z : R), d (k • z) = k • d z := fun k z => map_nsmul (AddMonoidHom.mk' d w081924) k z
  have hs : ∀ (k : ℕ) (z : R), d (d^[k] z) = d^[k + 1] z := fun k z => (w987510 d k z).symm
  induction n with
  | zero => simp
  | succ n ih =>
    have key := Finset.sum_antidiagonal_choose_succ_nsmul (M := R) (fun i j => d^[i] x * d^[j] y) n
    rw [key, w987510, ih, hsum]
    simp only [w239453, hmul, smul_add, Finset.sum_add_distrib, hs]
    refine (add_comm _ _).trans ?_
    congr 1
    exact Finset.sum_congr rfl fun w842588 hij => by
      rw [Nat.choose_symm_of_eq_add (Finset.HasAntidiagonal.mem_antidiagonal.mp hij).symm]

theorem w372706 {R : Type*} [CommRing R] (d : R → R) (w081924 : ∀ x y, d (x + y) = d x + d y)
    (hmul : ∀ x y, d (x * y) = d x * y + x * d y) (p : ℕ) (hp : p.Prime)
    (hc : ∀ k, 0 < k → k < p → ∀ z : R, p.choose k • z = 0) (x y : R) :
    d^[p] (x * y) = d^[p] x * y + x * d^[p] y := by
  rw [v349721 d w081924 hmul, Finset.sum_eq_add_of_mem (p, 0) (0, p) (by simp) (by simp)
    (by simp [hp.ne_zero])]
  · simp
  · rintro ⟨i, j⟩ hij w713276
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    simp only [ne_eq, Prod.mk.injEq] at w713276
    exact hc i (by omega) (by omega) _

section
variable (p : ℕ) [Fact p.Prime] (b : ℕ)

def w440979 (f : w101355 p) : w101355 p := f.sum fun j q => Polynomial.monomial j (pderiv 0 q)

theorem w585585 (f : w101355 p) (n : ℕ) : (w440979 p f).coeff n = pderiv 0 (f.coeff n) := by
  rw [w440979, Polynomial.sum_def, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> first | rfl | simp [h] | simp_all

theorem w717439 (f g : w101355 p) : w440979 p (f + g) = w440979 p f + w440979 p g := by
  ext n
  simp only [w585585, Polynomial.coeff_add, map_add]

theorem w244158 (f g : w101355 p) :
    w440979 p (f * g) = w440979 p f * g + f * w440979 p g := by
  refine Polynomial.ext fun n => ?_
  simp only [Polynomial.coeff_add, Polynomial.coeff_mul, w585585, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  refine (add_comm _ _).trans ?_
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

theorem w953354 (q : w669257 p) : w440979 p (Polynomial.C q) = Polynomial.C (pderiv 0 q) := by
  ext n
  rw [w585585, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

theorem w469959 : w440979 p (Polynomial.X : w101355 p) = 0 := by
  ext n
  rw [w585585, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs <;> simp

theorem w447113 (f : w101355 p) : w908460 p b f =
    w440979 p f - Polynomial.C (C (b : w646443 p) * X 1 ^ p * X 0 ^ (p - 1)) * Polynomial.derivative f := rfl

theorem w663943 (f g : w101355 p) : w908460 p b (f + g) = w908460 p b f + w908460 p b g := by
  rw [w447113, w447113, w447113, w717439, Polynomial.derivative_add]
  ring

theorem w755220 (f g : w101355 p) : w908460 p b (f * g) = w908460 p b f * g + f * w908460 p b g := by
  rw [w447113, w447113, w447113, w244158, Polynomial.derivative_mul]
  ring

theorem w751648 (q : w669257 p) : w908460 p b (Polynomial.C q) = Polynomial.C (pderiv 0 q) := by
  rw [w447113, w953354, Polynomial.derivative_C, mul_zero, sub_zero]

theorem w785742 : w908460 p b Polynomial.X = -Polynomial.C (C (b : w646443 p) * X 1 ^ p * X 0 ^ (p - 1)) := by
  rw [w447113, w469959, Polynomial.derivative_X, mul_one, zero_sub]

theorem w223007 (n : ℕ) (q : w669257 p) :
    (w908460 p b)^[n] (Polynomial.C q) =
      Polynomial.C ((⇑(pderiv 0 : Derivation (w646443 p) (w669257 p) (w669257 p)))^[n] q) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [w987510, ih, w751648, w987510]

theorem w156011 (c q : w669257 p) (hc : pderiv 0 c = 0) (n : ℕ) :
    (⇑(pderiv 0 : Derivation (w646443 p) (w669257 p) (w669257 p)))^[n] (c * q) =
      c * (⇑(pderiv 0 : Derivation (w646443 p) (w669257 p) (w669257 p)))^[n] q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [w987510, ih, Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul,
      w987510]

theorem w766876 (m : ℕ) : pderiv 0 (X 0 ^ (m + 1) : w669257 p) = ((m : w669257 p) + 1) * X 0 ^ m := by
  simp [Derivation.leibniz_pow, pderiv_X_self, nsmul_eq_mul]

theorem w325249 (m : ℕ) :
    (⇑(pderiv 0 : Derivation (w646443 p) (w669257 p) (w669257 p)))^[m] (X 0 ^ m) = (m.factorial : w669257 p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [w017977, w766876, w156011 p _ _ (by simp), ih,
      Nat.factorial_succ]
    push_cast
    ring

theorem w942348 (i : Fin 2) : pderiv 0 (pderiv 0 (X i : w669257 p)) = 0 := by
  by_cases h : i = 0
  · subst h
    simp [pderiv_X_self]
  · simp [pderiv_X, Pi.single_apply, h]

theorem w027860 (q : w669257 p) (hq : pderiv 0 (pderiv 0 q) = 0) :
    (⇑(pderiv 0 : Derivation (w646443 p) (w669257 p) (w669257 p)))^[p] q = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have h : ∀ n, (⇑(pderiv 0 : Derivation (w646443 p) (w669257 p) (w669257 p)))^[n + 1 + 1] q = 0 := fun n => by
    rw [w017977, w017977, hq]
    exact Function.iterate_fixed (map_zero _) n
  have h2 := h (p - 2)
  rwa [show p - 2 + 1 + 1 = p by omega] at h2

theorem w320458 : (((p - 1).factorial : ℕ) : w669257 p) = -1 := by
  have hK : (((p - 1).factorial : ℕ) : w646443 p) = -1 := by
    rw [← map_natCast (algebraMap (ZMod p) (w646443 p)), ZMod.wilsons_lemma, map_neg, map_one]
  have hC : (((p - 1).factorial : ℕ) : w669257 p) = C (((p - 1).factorial : ℕ) : w646443 p) := by simp
  rw [hC, hK, map_neg, map_one]

theorem w153731 (k : ℕ) (hk : 0 < k) (hkp : k < p) (z : w101355 p) : p.choose k • z = 0 := by
  have h0 : ((p.choose k : ℕ) : w646443 p) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) (w646443 p)),
      (CharP.cast_eq_zero_iff (ZMod p) p _).mpr ((Fact.out : p.Prime).dvd_choose_self hk.ne' hkp), map_zero]
  have h1 : ((p.choose k : ℕ) : w101355 p) = Polynomial.C (C ((p.choose k : ℕ) : w646443 p)) := by simp
  rw [nsmul_eq_mul, h1, h0, map_zero, map_zero, zero_mul]

theorem w827502 (x y : w101355 p) :
    (w908460 p b)^[p] (x + y) = (w908460 p b)^[p] x + (w908460 p b)^[p] y :=
  v520641 (w908460 p b) (w663943 p b) p x y

theorem w328960 (x y : w101355 p) :
    (w908460 p b)^[p] (x * y) = (w908460 p b)^[p] x * y + x * (w908460 p b)^[p] y :=
  w372706 (w908460 p b) (w663943 p b) (w755220 p b) p Fact.out (w153731 p) x y

theorem w763824 (q : w669257 p) : (w908460 p b)^[p] (Polynomial.C q) = 0 := by
  induction q using MvPolynomial.induction_on
  next a => rw [w223007, w027860 p _ (by simp), map_zero]
  next w087246 w105579 h1 h2 => rw [map_add Polynomial.C w087246 w105579, w827502, h1, h2, add_zero]
  next q i h =>
    rw [map_mul Polynomial.C q (X i), w328960, h, w223007,
      w027860 p _ (w942348 p i), map_zero, zero_mul, mul_zero, add_zero]

theorem w775080 : (w908460 p b)^[p] Polynomial.X = Polynomial.C (C (b : w646443 p) * X 1 ^ p) := by
  have hp := (Fact.out : p.Prime).one_lt
  have h := w017977 (w908460 p b) (p - 1) Polynomial.X
  rw [Nat.sub_add_cancel hp.le] at h
  have hc : pderiv 0 (-(C (b : w646443 p) * X 1 ^ p) : w669257 p) = 0 := by
    simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, Pi.single_apply]
  rw [h, w785742, ← Polynomial.C_neg, w223007, ← neg_mul, w156011 p _ _ hc,
    w325249, w320458, mul_neg_one, neg_neg]

theorem w088436 (n : ℕ) : (w908460 p b)^[p] (Polynomial.X ^ n) =
    Polynomial.C (C (b : w646443 p) * X 1 ^ p) * Polynomial.derivative (Polynomial.X ^ n : w101355 p) := by
  induction n with
  | zero => rw [pow_zero, Polynomial.derivative_one, mul_zero, ← Polynomial.C_1, w763824]
  | succ n ih =>
    rw [pow_succ, w328960, ih, w775080, Polynomial.derivative_mul, Polynomial.derivative_X]
    ring

end

end w567037

theorem w319801 : w567037 := by
  intro p _ b f
  induction f using Polynomial.induction_on'
  next g h hg hh => rw [w567037.w827502, hg, hh, Polynomial.derivative_add, mul_add]
  next n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, w567037.w328960, w567037.w763824,
      w567037.w088436, Polynomial.derivative_C_mul]
    ring

end w439130.v447140.w851393
