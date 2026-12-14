import Mathlib

namespace w439130.w705092.w541206.w911996.w893334

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

private lemma w492591 (y z : K) (m : Fin 2 →₀ ℕ) :
    (∏ i, (![y, z] : Fin 2 → K) i ^ m i) = y ^ m 0 * z ^ m 1 := by
  rw [Fin.prod_univ_two]; rfl

private lemma w068040 {t : Γ₀} (ht : 1 ≤ t) {p q : ℕ} (h : p ≤ q) : t ^ p ≤ t ^ q := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact le_mul_of_one_le_right' (one_le_pow_of_one_le' ht r)

private lemma w312717 (v : Valuation K Γ₀) (y z : K) (G : MvPolynomial (Fin 2) K) (c : Γ₀) (hc : c ≠ 0)
    (hG : ∀ m ∈ G.support, v (G.coeff m) < 1 ∧ v y ^ m 0 * v z ^ m 1 ≤ c) :
    v (MvPolynomial.eval ![y, z] G) < c := by
  rw [MvPolynomial.eval_eq']
  refine Valuation.map_sum_lt v hc fun m hm => ?_
  obtain ⟨h1, h2⟩ := hG m hm
  rw [w492591, map_mul, map_mul, map_pow, map_pow]
  calc v (G.coeff m) * (v y ^ m 0 * v z ^ m 1) ≤ v (G.coeff m) * c := by gcongr
    _ < 1 * c := by
        rcases eq_or_ne (v (G.coeff m)) 0 with h0 | h0
        · rw [h0, zero_mul, one_mul]; exact zero_lt_iff.mpr hc
        · exact mul_lt_mul_of_pos_right h1 (zero_lt_iff.mpr hc)
    _ = c := one_mul c

theorem w079278 (v : Valuation K Γ₀) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (y z : K) (hy : 1 ≤ v y)
    (hz : 1 ≤ v z) (G : MvPolynomial (Fin 2) K)
    (hG : ∀ m ∈ G.support, m 0 * a + m 1 * b < a * b ∧ v (G.coeff m) < 1)
    (h : z ^ a - y ^ b + MvPolynomial.eval ![y, z] G = 0) : v z ^ a = v y ^ b := by
  have hy0 : v y ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hy)
  have w333658 : v z ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hz)
  rcases lt_trichotomy (v z ^ a) (v y ^ b) with hlt | heq | hgt
  · exfalso
    have hc : v y ^ b ≠ 0 := pow_ne_zero _ hy0
    have w800715 : v (MvPolynomial.eval ![y, z] G) < v y ^ b := by
      refine w312717 v y z G _ hc fun m hm => ⟨(hG m hm).2, ?_⟩
      have hw := (hG m hm).1
      refine (pow_le_pow_iff_left₀ (zero_le) (zero_le) ha.ne').mp ?_
      calc (v y ^ m 0 * v z ^ m 1) ^ a = v y ^ (m 0 * a) * (v z ^ a) ^ m 1 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (m 1) a]
        _ ≤ v y ^ (m 0 * a) * (v y ^ b) ^ m 1 := by gcongr
        _ = v y ^ (m 0 * a + m 1 * b) := by rw [← pow_mul, ← pow_add, mul_comm b]
        _ ≤ v y ^ (a * b) := w068040 hy hw.le
        _ = (v y ^ b) ^ a := by rw [← pow_mul, mul_comm]
    have hsum : v (z ^ a + MvPolynomial.eval ![y, z] G) < v y ^ b :=
      lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (by rwa [map_pow]) w800715)
    have e : z ^ a - y ^ b + MvPolynomial.eval ![y, z] G = -(y ^ b) + (z ^ a + MvPolynomial.eval ![y, z] G) := by
      ring
    rw [e] at h
    have key : v (-(y ^ b) + (z ^ a + MvPolynomial.eval ![y, z] G)) = v (-(y ^ b)) :=
      Valuation.map_add_eq_of_lt_left v (by rw [Valuation.map_neg, map_pow]; exact hsum)
    rw [h, map_zero, Valuation.map_neg, map_pow] at key
    exact hc key.symm
  · exact heq
  · exfalso
    have hc : v z ^ a ≠ 0 := pow_ne_zero _ w333658
    have w800715 : v (MvPolynomial.eval ![y, z] G) < v z ^ a := by
      refine w312717 v y z G _ hc fun m hm => ⟨(hG m hm).2, ?_⟩
      have hw := (hG m hm).1
      refine (pow_le_pow_iff_left₀ (zero_le) (zero_le) hb.ne').mp ?_
      calc (v y ^ m 0 * v z ^ m 1) ^ b = (v y ^ b) ^ m 0 * v z ^ (m 1 * b) := by
              rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (m 0) b]
        _ ≤ (v z ^ a) ^ m 0 * v z ^ (m 1 * b) := by gcongr
        _ = v z ^ (m 0 * a + m 1 * b) := by rw [← pow_mul, ← pow_add, mul_comm a]
        _ ≤ v z ^ (a * b) := w068040 hz hw.le
        _ = (v z ^ a) ^ b := by rw [← pow_mul]
    have hsum : v (-(y ^ b) + MvPolynomial.eval ![y, z] G) < v z ^ a :=
      lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (by rwa [Valuation.map_neg, map_pow]) w800715)
    have e : z ^ a - y ^ b + MvPolynomial.eval ![y, z] G = z ^ a + (-(y ^ b) + MvPolynomial.eval ![y, z] G) := by
      ring
    rw [e] at h
    have key : v (z ^ a + (-(y ^ b) + MvPolynomial.eval ![y, z] G)) = v (z ^ a) :=
      Valuation.map_add_eq_of_lt_left v (by rw [map_pow]; exact hsum)
    rw [h, map_zero, map_pow] at key
    exact hc key.symm

end w439130.w705092.w541206.w911996.w893334
