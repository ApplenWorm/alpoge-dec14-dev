module
public import P.M15260

@[expose] public section

namespace w387988

open NumberField IsDedekindDomain Polynomial

private lemma w505869 {R : Type} [CommRing R] {n : ℕ} {f : R[X]}
    (hf : f.natDegree ≤ n) (e z : R) : w009707 n f (e * z) z = z ^ n * f.eval e := by
  rw [w009707, eval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have w815141 : z ^ n = z ^ (n - i) * z ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
  rw [w815141, mul_pow]
  ring

private lemma w919390 {R : Type} [CommRing R] (n : ℕ) (f : R[X]) (x y z : R) :
    w009707 n f x z - w009707 n f y z = (x - y) * ∑ i ∈ Finset.range (n + 1),
      f.coeff i * (∑ j ∈ Finset.range i, x ^ j * y ^ (i - 1 - j)) * z ^ (n - i) := by
  rw [w009707, w009707, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (-(f.coeff i * z ^ (n - i))) * geom_sum₂_mul x y i

private lemma w642063 {R : Type} [CommRing R] {n : ℕ} {f : R[X]}
    (hf : f.natDegree < n) (x z : R) :
    w009707 n f x z = z * ∑ i ∈ Finset.range (n + 1), f.coeff i * x ^ i * z ^ (n - i - 1) := by
  rw [w009707, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) with h | rfl
  · obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
    have h1 : n - i - 1 = k := by omega
    rw [h1, hk, pow_succ]
    ring
  · simp [coeff_eq_zero_of_natDegree_lt hf]

private lemma w403308 {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (hab : a * b = 1) : a = 1 :=
  le_antisymm ha <| calc
    1 = a * b := hab.symm
    _ ≤ a := mul_le_of_le_one_right' hb

theorem w106030 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) (f : R[X])
    (x z : R) : w009707 n (f.map φ) (φ x) (φ z) = φ (w009707 n f x z) := by
  simp [w009707, map_sum, coeff_map]

theorem w051644 {K : Type} [Field K] {n : ℕ} {f : K[X]} (hf : f.natDegree ≤ n)
    (x : K) {z : K} (hz : z ≠ 0) : w009707 n f x z = z ^ n * f.eval (x / z) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum, w009707]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have w815141 : z ^ n = z ^ (n - i) * z ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
  have hzi : z ^ i ≠ 0 := pow_ne_zero _ hz
  rw [w815141, div_pow]
  field_simp

theorem w810547 {L : Type} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 L)) {n : ℕ} {f : L[X]} (hf : f.natDegree ≤ n)
    (w639332 : ∀ i, v.valuation L (f.coeff i) ≤ 1) {e : L} (he : f.IsRoot e)
    (w000881 : v.valuation L e ≤ 1) {x z : L} (hx : v.valuation L x ≤ 1) (hz : v.valuation L z ≤ 1)
    (hF : v.valuation L (w009707 n f x z) = 1) : v.valuation L (x - e * z) = 1 := by
  set w := v.valuation L
  have w134867 : w (e * z) ≤ 1 := by rw [map_mul]; exact mul_le_one' w000881 hz
  have hQ : w (∑ i ∈ Finset.range (n + 1),
      f.coeff i * (∑ j ∈ Finset.range i, x ^ j * (e * z) ^ (i - 1 - j)) * z ^ (n - i)) ≤ 1 := by
    refine w.map_sum_le fun i _ => ?_
    rw [map_mul, map_mul, map_pow]
    refine mul_le_one' (mul_le_one' (w639332 i) (w.map_sum_le fun j _ => ?_)) (pow_le_one' hz _)
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (pow_le_one' hx _) (pow_le_one' w134867 _)
  have hfac := w919390 n f x (e * z) z
  rw [w505869 hf, he.eq_zero, mul_zero, sub_zero] at hfac
  rw [hfac, map_mul] at hF
  exact w403308 ((w.map_sub _ _).trans (max_le hx w134867)) hQ hF

theorem w075592 {L : Type} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 L)) {n : ℕ} {f : L[X]} (hf : f.natDegree < n)
    (w639332 : ∀ i, v.valuation L (f.coeff i) ≤ 1) {x z : L} (hx : v.valuation L x ≤ 1)
    (hz : v.valuation L z ≤ 1) (hF : v.valuation L (w009707 n f x z) = 1) :
    v.valuation L z = 1 := by
  set w := v.valuation L
  have hQ : w (∑ i ∈ Finset.range (n + 1), f.coeff i * x ^ i * z ^ (n - i - 1)) ≤ 1 := by
    refine w.map_sum_le fun i _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow]
    exact mul_le_one' (mul_le_one' (w639332 i) (pow_le_one' hx _)) (pow_le_one' hz _)
  rw [w642063 hf, map_mul] at hF
  exact w403308 hz hQ hF

theorem w398225 {L : Type} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 L)) {c : L} (hc : IsIntegral ℤ c) : v.valuation L c ≤ 1 :=
  v.valuation_le_one (⟨c, hc⟩ : 𝓞 L)

end w387988
