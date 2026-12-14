import P.M70313
import P.M03498

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem w216517 : w436924 := by
  intro w862524 w886819 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch w144644 w875379 l P hl hE hfP
  have := hx.closed
  by_contra hn
  push Not at hn
  set H0 := v510590 K ({1, x} : Finset K) with w152520
  set w465394 := v892529 K t + H0 with w076856
  obtain ⟨w, hwl, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := l) (by rintro rfl; simp at hl)
  have w815067 : l = K ∙ w := (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hwl) (by rw [finrank_span_singleton hw0, hl])).symm
  obtain ⟨M, hM⟩ := (w862524 L Ω K t x ht hx W G ⊥ w).1 w144644.span (by simpa using hw0)
  have hst := (w144644.step ⊥ w M hM).1
  rw [bot_sup_eq, w144644.bot.1, sub_zero, ← w815067] at hst
  set a := B P P
  set b := B P w465394
  set cc := B w465394 w465394
  set β := B (v892529 K t) w465394
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * |b| + |cc|) / a + |β| / B (v892529 K t) P + 1)
  have w674330 : 0 ≤ (2 * |b| + |cc|) / a := div_nonneg (by positivity) hn.le
  have w399631 : 0 ≤ |β| / B (v892529 K t) P := div_nonneg (abs_nonneg _) hfP.le
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have w960052 : 2 * |b| + |cc| < m * a := by
    have : (2 * |b| + |cc|) / a < m := by linarith
    rwa [div_lt_iff₀ hn] at this
  have hmf : |β| < m * B (v892529 K t) P := by
    have : |β| / B (v892529 K t) P < m := by linarith
    rwa [div_lt_iff₀ hfP] at this
  have hm0 : (0 : ℝ) < m := by linarith
  have w125084 : (m : ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hmN : 0 < m := by exact_mod_cast hm0
  set q : ℚ := 1 / (m : ℚ) with hq
  have hqr : (q : ℝ) = 1 / m := by rw [hq]; push_cast; ring
  have w158248 : ∀ X, B X (P - q • w465394) = B X P - q * B X w465394 := fun X => by
    simp only [map_sub, map_smul, Rat.smul_def]
  have w828439 : ∀ X, B (P - q • w465394) X = B P X - q * B w465394 X := fun X => by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Rat.smul_def]
  have w717890 : B (P - q • w465394) (P - q • w465394) = a - 2 * q * b + q ^ 2 * cc := by
    rw [w828439, w158248, w158248, hB.symm w465394 P]; ring
  have hfq : B (v892529 K t) (P - q • w465394) = B (v892529 K t) P - q * β := w158248 _
  have w094685 : (q : ℝ) * m = 1 := by rw [hqr]; field_simp
  have w190203 : (0 : ℝ) < q := by rw [hqr]; positivity
  have w456038 : 0 < B (P - q • w465394) (P - q • w465394) := by
    rw [w717890]
    have e1 : -(2 * q * b) ≥ -(2 * q * |b|) := by nlinarith [le_abs_self b]
    have e2 : (q : ℝ) ^ 2 * cc ≥ -(q * |cc|) := by
      have h3 : (q : ℝ) ≤ 1 := by nlinarith
      have h4 : (q : ℝ) ^ 2 * cc ≥ (q : ℝ) ^ 2 * (-|cc|) :=
        mul_le_mul_of_nonneg_left (neg_abs_le cc) (by positivity)
      have h5 : (q : ℝ) ^ 2 * |cc| ≤ q * |cc| :=
        mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg cc)
      linarith
    have w694113 : (q : ℝ) * (2 * |b| + |cc|) < 1 * a := by
      rw [← w094685]; nlinarith
    nlinarith
  have w475049 : 0 < B (v892529 K t) (P - q • w465394) := by
    rw [hfq]
    have : (q : ℝ) * |β| < 1 * B (v892529 K t) P := by rw [← w094685]; nlinarith
    nlinarith [le_abs_self β]
  have hP' := w886819 L Ω K t x ht hx B hB _ w456038 w475049
  have h1 : w618655 L Ω (c l - q • w465394) := by
    have := w303384 hE hP'
    rwa [show c l - P + (P - q • w465394) = c l - q • w465394 by abel] at this
  have h2 : w618655 L Ω ((m : ℚ) • c l - w465394) := by
    have := w658471 (q := (m : ℚ)) (by positivity) h1
    rwa [smul_sub, smul_smul, hq, mul_one_div_cancel w125084, one_smul] at this
  have w745081 : w900565 L Ω ((m : ℚ) • (M - D) - w465394) ((m : ℚ) • c l - w465394) := by
    obtain ⟨s0, hs0, h0⟩ := hst.symm
    exact w900565.v121055 ⟨s0 ^ m, pow_ne_zero _ hs0, fun V hV => by rw [w369150, w369150, h0 V hV, mul_pow, map_pow]⟩
      w900565.rfl
  obtain ⟨s, hs0, w127074⟩ := w508209.mp (w745081.w243037 h2)
  refine w875379 w hw0 m hmN s hs0 fun V hV => ?_
  obtain ⟨u, hu⟩ := w211147 D V
  have hu' := w023851.mp hu
  have hu0 := w113527 hu
  obtain ⟨g, hg0, hg⟩ := w828199 M V
  obtain ⟨τ, w551961, hτ⟩ := w828199 (v892529 K t) V
  obtain ⟨ξ, w218222, hξ⟩ := w828199 H0 V
  have w079977 : V.valuation τ ≠ 0 := by simpa using w551961
  have w577378 : V.valuation ξ ≠ 0 := by simpa using w218222
  have w173606 : V.valuation g ≠ 0 := by simpa using hg0
  have hvu : V.valuation u ≠ 0 := by simpa using hu0
  have hk : V.valuation (s * (u / g) ^ m) * (V.valuation τ * V.valuation ξ) ≤ 1 := by
    have hs := w127074 V hV
    rw [w247293, w369150, w247293, w076856, w962835, ← hg, ← hu', ← hτ, ← hξ] at hs
    rw [map_mul, map_pow, map_div₀]
    calc V.valuation s * (V.valuation u / V.valuation g) ^ m * (V.valuation τ * V.valuation ξ)
        ≤ (V.valuation g / V.valuation u) ^ m / (V.valuation τ * V.valuation ξ) *
            (V.valuation u / V.valuation g) ^ m * (V.valuation τ * V.valuation ξ) :=
          mul_le_mul_left (mul_le_mul_left hs _) _
      _ = 1 := by
        rw [div_pow, div_pow]
        simp only [div_eq_mul_inv]
        rw [show V.valuation g ^ m * (V.valuation u ^ m)⁻¹ * (V.valuation τ * V.valuation ξ)⁻¹ *
            (V.valuation u ^ m * (V.valuation g ^ m)⁻¹) * (V.valuation τ * V.valuation ξ) =
            (V.valuation g ^ m * (V.valuation g ^ m)⁻¹) * (V.valuation u ^ m * (V.valuation u ^ m)⁻¹) *
            ((V.valuation τ * V.valuation ξ) * (V.valuation τ * V.valuation ξ)⁻¹) by ac_rfl]
        rw [mul_inv_cancel₀ (pow_ne_zero _ w173606), mul_inv_cancel₀ (pow_ne_zero _ hvu),
          mul_inv_cancel₀ (mul_ne_zero w079977 w577378), one_mul, one_mul]
  have hτ1 : 1 ≤ V.valuation τ := by rw [hτ, w577806]; exact le_max_left _ _
  have w965594 : V.valuation (algebraMap Ω K t) ≤ V.valuation τ := by rw [hτ, w577806]; exact le_max_right _ _
  have w512697 : 1 ≤ V.valuation ξ := by rw [hξ, w152520, w538253]; exact le_max_left _ _
  have w080462 : V.valuation x ≤ V.valuation ξ := by
    rw [hξ, w152520, w538253]
    simpa using le_max_right (1 : V.ValueGroup) (V.valuation x)
  set y := s * (u / g) ^ m
  refine ⟨u / g, u, div_ne_zero hu0 hg0, hu, ?_, ?_, ?_, ?_⟩
  · rw [div_div_cancel₀ hu0, w439119]
    obtain ⟨z, hz, hz'⟩ := (hM.2 V hV g).mpr hg.le
    rw [Submodule.mem_bot] at hz
    simpa [hz] using hz'
  · rw [← V.valuation_le_one_iff]
    refine le_trans ?_ hk
    exact le_mul_of_one_le_right' (one_le_mul hτ1 w512697)
  · rw [← V.valuation_le_one_iff, map_mul]
    refine le_trans ?_ hk
    exact mul_le_mul_right (w965594.trans (le_mul_of_one_le_right' w512697)) _
  · rw [← V.valuation_le_one_iff, map_mul]
    refine le_trans ?_ hk
    exact mul_le_mul_right (w080462.trans (le_mul_of_one_le_left' hτ1)) _

end w439130.w893729.w657597
