import P.M69287

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

namespace w994383

theorem w266760 (a : ℂ) (h : a ^ 3 = 2) : ‖a‖ < 2 := by
  have h3 : ‖a‖ ^ 3 = 2 := by rw [← norm_pow, h]; simp
  by_contra hc
  push Not at hc
  have : (2 : ℝ) ^ 3 ≤ ‖a‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hc 3
  norm_num at this
  linarith

theorem w297994 (n : ℕ) (hn : 0 < n) (a : ℂ) (h : a ^ 3 = 2) : (a - 3) ^ n + 1 ≠ 0 := by
  intro h'
  have h1 : ‖(a - 3) ^ n‖ = 1 := by rw [eq_neg_of_add_eq_zero_left h']; simp
  have h2 : 1 < ‖a - 3‖ := by
    have ha := w266760 a h
    have h3 : ‖(3 : ℂ)‖ = 3 := by simp
    have := norm_sub_norm_le (3 : ℂ) a
    rw [norm_sub_rev] at this
    linarith
  rw [norm_pow] at h1
  have := one_lt_pow₀ h2 hn.ne'
  linarith

theorem w545368 (P : ℤ[X]) (hP : (P.map (Int.castRingHom ℚ)).Separable) :
    ∃ M : ℤ, M ≠ 0 ∧ ∃ u v : ℤ[X], u * P + v * derivative P = C M := by
  obtain ⟨a, b, hab⟩ := (separable_def' _).1 hP
  obtain ⟨d1, w110546, h1⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) a
  obtain ⟨d2, w469865, h2⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) b
  refine ⟨d1 * d2, mul_ne_zero (nonZeroDivisors.ne_zero w110546) (nonZeroDivisors.ne_zero w469865),
    C d2 * IsLocalization.integerNormalization (nonZeroDivisors ℤ) a,
    C d1 * IsLocalization.integerNormalization (nonZeroDivisors ℤ) b, ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
  rw [algebraMap_int_eq] at h1 h2
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, ← derivative_map, h1, h2]
  rw [zsmul_eq_mul, zsmul_eq_mul]
  simp only [eq_intCast, ← Polynomial.C_eq_intCast]
  push_cast
  rw [C_mul]
  linear_combination (C (d1 : ℚ) * C (d2 : ℚ)) * hab

end w994383

theorem w995584 : w994383 := by
  intro n hn
  have key : ∀ a : ℂ, a ^ 3 = 2 → (a - 3) ^ n + 1 ≠ 0 := w994383.w297994 n hn
  have hP : (((X ^ 3 - 2) * v248312 n).map (Int.castRingHom ℚ)).Separable := by
    rw [separable_def, Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ]
    intro a
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    have e2 : (aeval a) (2 : ℚ[X]) = 2 := map_ofNat _ 2
    have w694113 : (aeval a) (3 : ℚ[X]) = 3 := map_ofNat _ 3
    have w121947 : (aeval a) (derivative ((X - 3 : ℚ[X]) ^ n)) = n * (a - 3) ^ (n - 1) := by
      rw [derivative_pow]
      simp [w694113]
    simp [v248312] at h1 h2
    rw [e2, w694113, w121947] at h2
    rw [e2, w694113] at h1
    rcases h1 with h | h
    · have ha : a ^ 3 = 2 := sub_eq_zero.1 h
      rw [h, zero_mul, add_zero] at h2
      rcases mul_eq_zero.1 h2 with h3 | h3
      · rcases mul_eq_zero.1 h3 with h4 | h4
        · norm_num at h4
        · have : a = 0 := pow_eq_zero_iff (by norm_num) |>.1 h4
          rw [this] at ha
          norm_num at ha
      · exact key a ha h3
    · rw [h, mul_zero, zero_add] at h2
      have hf : a ^ 3 - 2 ≠ 0 := fun hf => key a (sub_eq_zero.1 hf) h
      have w773225 : a - 3 ≠ 0 := by
        intro h0
        rw [h0, zero_pow hn.ne'] at h
        norm_num at h
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      exact mul_ne_zero hf (mul_ne_zero hn' (pow_ne_zero _ w773225)) h2
  obtain ⟨M, hM, u, v, huv⟩ := w994383.w545368 _ hP
  generalize (X ^ 3 - 2) * v248312 n = P at huv ⊢
  refine ⟨10 * M, mul_ne_zero (by norm_num) hM, ?_⟩
  intro κ _ hN
  have w754179 : (10 : κ) ≠ 0 := by
    intro h; apply hN; push_cast; rw [h, zero_mul]
  have hMk : (M : κ) ≠ 0 := by
    intro h; apply hN; push_cast; rw [h, mul_zero]
  refine ⟨w754179, ?_⟩
  rw [separable_def']
  have := congrArg (Polynomial.map (Int.castRingHom κ)) huv
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← derivative_map, map_C] at this
  refine ⟨C (M : κ)⁻¹ * u.map (Int.castRingHom κ), C (M : κ)⁻¹ * v.map (Int.castRingHom κ), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, this, ← C_mul]
  simp [hMk]

end w439130.w705092.w113691
