import P.M15463

noncomputable section

open NumberField Module Polynomial

namespace w439130.w705092.w564828
open v746865

namespace w520994

theorem w093561 (a : ℂ) {b : ℂ} (hb : b ≠ 0) :
    ∃ c ≥ (1 : ℝ), ∀ t : ℝ, c ≤ t → t ≤ c * ‖a - t * b‖ ∧ ‖a - t * b‖ ≤ c * t := by
  have w055743 : 0 < ‖b‖ := norm_pos_iff.2 hb
  have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
  have h1 : 0 ≤ 2 * ‖a‖ / ‖b‖ := by positivity
  have h2 : 0 ≤ 2 / ‖b‖ := by positivity
  refine ⟨1 + 2 * ‖a‖ / ‖b‖ + 2 / ‖b‖ + (‖a‖ + ‖b‖), by linarith, fun t ht => ?_⟩
  have w038255 : 1 ≤ t := by linarith
  have hn : ‖(t : ℂ) * b‖ = t * ‖b‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have w800715 : t * ‖b‖ - ‖a‖ ≤ ‖a - t * b‖ := by
    rw [← hn, norm_sub_rev]
    exact norm_sub_norm_le _ _
  have w974735 : ‖a - t * b‖ ≤ ‖a‖ + t * ‖b‖ := hn ▸ norm_sub_le _ _
  have h3 : 2 * ‖a‖ ≤ t * ‖b‖ := (div_le_iff₀ w055743).1 (by linarith)
  have h4 : t ≤ 2 / ‖b‖ * ‖a - t * b‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ w055743]
    linarith
  have h5 := norm_nonneg (a - t * b)
  constructor
  · exact h4.trans (mul_le_mul_of_nonneg_right (by linarith) h5)
  · nlinarith

theorem w537595 {n : ℕ} (hn : 0 < n) :
    ∃ r s : ℂ, r ≠ 1 ∧ s ≠ 1 ∧ ∀ x : ℂ, n + 2 * x - n * x ^ 2 = -n * ((r - x) * (s - x)) := by
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq (1 + (n : ℂ) ^ 2) two_pos
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h : ∀ x : ℂ, n + 2 * x - n * x ^ 2 = -n * (((1 + q) / n - x) * ((1 - q) / n - x)) := by
    intro x
    field_simp
    linear_combination -hq
  refine ⟨(1 + q) / n, (1 - q) / n, fun h1 => ?_, fun h1 => ?_, h⟩ <;>
  · have := h 1
    rw [h1] at this
    norm_num at this

theorem w192363 {n : ℕ} (hn : 0 < n) : ∃ B ≥ (1 : ℝ), ∀ t : ℝ, B ≤ t → ∀ z : Fin (n + 1) → ℂ,
    lift n t = ∏ i, (X - C (z i)) → t ^ 2 ≤ B * ∏ i, ‖n + 2 * z i - n * z i ^ 2‖ ∧
      ∏ i, ‖n + 2 * z i - n * z i ^ 2‖ ≤ B * t ^ 2 := by
  obtain ⟨r, s, hr, hs, h⟩ := w537595 hn
  obtain ⟨c, hc, hc'⟩ := w093561 (r ^ n * (1 + r)) (sub_ne_zero.2 hr.symm)
  obtain ⟨c', hd, hd'⟩ := w093561 (s ^ n * (1 + s)) (sub_ne_zero.2 hs.symm)
  have hN : (1 : ℝ) ≤ (n : ℝ) ^ (n + 1) := one_le_pow₀ (by exact_mod_cast hn)
  have hcc : 1 ≤ c * c' := one_le_mul_of_one_le_of_one_le hc hd
  have hle : c * c' ≤ (n : ℝ) ^ (n + 1) * (c * c') := le_mul_of_one_le_left (by linarith) hN
  refine ⟨n ^ (n + 1) * (c * c'), hcc.trans hle, fun t ht z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hc' t ((le_mul_of_one_le_right (by linarith) hd).trans (hle.trans ht))
  obtain ⟨h3, h4⟩ := hd' t ((le_mul_of_one_le_left (by linarith) hc).trans (hle.trans ht))
  have hQ : ∏ i, ‖n + 2 * z i - n * z i ^ 2‖ =
      n ^ (n + 1) * (‖r ^ n * (1 + r) - t * (1 - r)‖ * ‖s ^ n * (1 + s) - t * (1 - s)‖) := by
    rw [← w513235 hz, ← w513235 hz]
    simp [h, Finset.prod_mul_distrib]
  rw [hQ]
  generalize ‖r ^ n * (1 + r) - t * (1 - r)‖ = x at *
  generalize ‖s ^ n * (1 + s) - t * (1 - s)‖ = y at *
  generalize (n : ℝ) ^ (n + 1) = N at *
  have w846707 : 0 ≤ t := by linarith
  have hx : 0 ≤ x := le_of_mul_le_mul_left (by linarith : c * 0 ≤ c * x) (by linarith)
  have hy : 0 ≤ y := le_of_mul_le_mul_left (by linarith : c' * 0 ≤ c' * y) (by linarith)
  constructor
  · calc t ^ 2 = t * t := sq t
      _ ≤ (c * x) * (c' * y) := mul_le_mul h1 h3 w846707 (by positivity)
      _ = c * c' * (x * y) := by ring
      _ ≤ N * (c * c') * (N * (x * y)) :=
        mul_le_mul hle (le_mul_of_one_le_left (by positivity) hN) (by positivity) (by positivity)
  · calc N * (x * y) ≤ N * ((c * t) * (c' * t)) := by gcongr
      _ = N * (c * c') * t ^ 2 := by ring

end w520994

end w439130.w705092.w564828
