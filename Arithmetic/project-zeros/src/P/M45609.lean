module
public import Mathlib

@[expose] public section

namespace w883580

open MeasureTheory

theorem w433398 {f de : ℝ → ℝ} {n β h H P s ϑ : ℝ} (w029106 : ∀ μ, 0 ≤ f μ) (w044520 : ∀ μ, f μ ≤ n)
    (hfm : Measurable f) (w509041 : ∀ μ < β, f μ = 0) (hf1 : ∀ μ ∈ Set.Ioc h H, f μ = 1)
    (hde : MonotoneOn de (Set.Ioi 0)) (w486942 : ∀ μ ∈ Set.Ioc 0 H, 0 ≤ de μ ∧ de μ ≤ μ * f μ) (hβ : 0 < β)
    (w893207 : β ≤ H) (hh : 0 < h) (w386711 : h ≤ H) (hP : 2 ≤ P) (w767865 : 4 * H / P ≤ h) (w370961 : 0 ≤ ϑ)
    (hs : s = de (H / P) ∨ (s = 0 ∧ de (H / P) ≤ ϑ)) :
    (∫ μ in Set.Ioc 0 (H / P), de μ / μ) - 4 * n * h / P - ϑ * Real.log (H / β) ≤
      (∫ μ in Set.Ioc (4 * h / P) h, min (μ * f μ) s / μ) + (∫ μ in Set.Ioc h H, min μ s / μ) -
        s * Real.log P := by
  have hP0 : 0 < P := by linarith
  have w152520 : 0 < H := lt_of_lt_of_le hh w386711
  have w143865 : 0 ≤ n := (w029106 0).trans (w044520 0)
  have w775709 : 0 ≤ ϑ * Real.log (H / β) := mul_nonneg w370961 (Real.log_nonneg ((one_le_div hβ).2 w893207))
  set a := H / P with w112074
  set b := 4 * h / P with w749989
  have ha0 : 0 < a := div_pos w152520 hP0
  have w055743 : 0 < b := div_pos (by linarith) hP0
  have w799314 : 4 * a ≤ h := by
    have := w767865
    rw [mul_div_assoc] at this
    exact this
  have w659569 : a ≤ h := by linarith
  have w934672 : a ≤ H := le_trans w659569 w386711
  have w368823 : 4 ≤ P := by
    have h1 := (div_le_iff₀ hP0).1 w767865
    nlinarith [mul_le_mul_of_nonneg_right w386711 hP0.le]
  have w514821 : b ≤ h := by
    rw [w749989, div_le_iff₀ hP0]
    nlinarith
  have hnb : 4 * n * h / P = n * b := by rw [w749989]; ring
  have w589829 : ∀ μ, 0 < μ → μ ≤ H → 0 ≤ de μ ∧ de μ ≤ μ * f μ := fun μ h1 h2 => w486942 μ ⟨h1, h2⟩
  have hmono : ∀ μ ν, 0 < μ → μ ≤ ν → de μ ≤ de ν := fun μ ν h1 h2 =>
    hde (Set.mem_Ioi.2 h1) (Set.mem_Ioi.2 (h1.trans_le h2)) h2
  have w327929 : ∀ μ, 0 < μ → μ ≤ H → de μ / μ ≤ n := by
    intro μ h1 h2
    rw [div_le_iff₀ h1]
    nlinarith [(w589829 μ h1 h2).2, w044520 μ]
  have w652942 : ∀ μ, 0 < μ → μ ≤ H → 0 ≤ de μ / μ := fun μ h1 h2 =>
    div_nonneg (w589829 μ h1 h2).1 h1.le
  have hs0 : 0 ≤ s := by
    rcases hs with h1 | h1
    · rw [h1]; exact (w589829 a ha0 w934672).1
    · rw [h1.1]
  have hIq : IntegrableOn (fun μ => de μ / μ) (Set.Ioc 0 H) := by
    refine Integrable.mono' (continuous_const : Continuous fun _ : ℝ => n).integrableOn_Ioc ?_ ?_
    · exact ((aemeasurable_restrict_of_monotoneOn measurableSet_Ioc
        (hde.mono Set.Ioc_subset_Ioi_self)).div aemeasurable_id).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (w652942 μ hμ.1 hμ.2)]
      exact w327929 μ hμ.1 hμ.2
  have w729087 : ∀ u v, 0 ≤ u → u ≤ v → v ≤ H → IntervalIntegrable (fun μ => de μ / μ) volume u v :=
    fun u v hu huv w573381 => (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).2
      (hIq.mono_set (Set.Ioc_subset_Ioc hu w573381))
  have hIm : IntegrableOn (fun μ => min (μ * f μ) s / μ) (Set.Ioc b h) := by
    refine Measure.integrableOn_of_bounded (M := n) measure_Ioc_lt_top.ne ?_ ?_
    · exact (((measurable_id.mul hfm).min measurable_const).div measurable_id).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
      have h0 : 0 < μ := w055743.trans hμ.1
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (le_min (mul_nonneg h0.le (w029106 μ)) hs0) h0.le),
        div_le_iff₀ h0]
      nlinarith [min_le_left (μ * f μ) s, w044520 μ]
  have w196553 : ∀ u v, b ≤ u → u ≤ v → v ≤ h →
      IntervalIntegrable (fun μ => min (μ * f μ) s / μ) volume u v :=
    fun u v hu huv w573381 => (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).2
      (hIm.mono_set (Set.Ioc_subset_Ioc hu w573381))
  have w103430 : ∀ c u v : ℝ, 0 < u → u ≤ v → IntervalIntegrable (fun μ => c / μ) volume u v := by
    intro c u v hu huv
    refine ContinuousOn.intervalIntegrable (continuousOn_const.div continuousOn_id fun x hx => ?_)
    rw [Set.uIcc_of_le huv] at hx
    exact (hu.trans_le hx.1).ne'
  have w483853 : ∀ c u v : ℝ, 0 < u → u ≤ v → ∫ μ in u..v, c / μ = c * Real.log (v / u) := by
    intro c u v hu huv
    rw [show (fun μ : ℝ => c / μ) = fun μ => c * μ⁻¹ from funext fun μ => div_eq_mul_inv c μ,
      intervalIntegral.integral_const_mul, integral_inv_of_pos hu (hu.trans_le huv)]
  rw [← intervalIntegral.integral_of_le ha0.le, ← intervalIntegral.integral_of_le w514821,
    ← intervalIntegral.integral_of_le w386711]
  rcases hs with hsB | ⟨w862527, w479579⟩
  ·
    have hsμ : ∀ μ, a ≤ μ → μ ≤ H → s ≤ μ * f μ := fun μ h1 h2 => by
      rw [hsB]; exact (hmono a μ ha0 h1).trans (w589829 μ (ha0.trans_le h1) h2).2
    have h3 : ∫ μ in h..H, min μ s / μ = s * Real.log (H / h) := by
      rw [← w483853 s h H hh w386711]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun μ hμ => ?_)
      rw [Set.uIoc_of_le w386711] at hμ
      have h1 := hsμ μ (w659569.trans hμ.1.le) hμ.2
      rw [hf1 μ hμ, mul_one] at h1
      rw [min_eq_right h1]
    rcases le_or_gt b a with hba | hab
    · have w298746 := intervalIntegral.integral_add_adjacent_intervals
        (w729087 0 b le_rfl w055743.le (hba.trans w934672)) (w729087 b a w055743.le hba w934672)
      have w927716 := intervalIntegral.integral_add_adjacent_intervals
        (w196553 b a le_rfl hba w659569) (w196553 a h hba w659569 le_rfl)
      have w604681 : ∫ μ in (0 : ℝ)..b, de μ / μ ≤ ∫ μ in (0 : ℝ)..b, n :=
        intervalIntegral.integral_mono_on_of_le_Ioo w055743.le (w729087 0 b le_rfl w055743.le (hba.trans w934672))
          intervalIntegrable_const fun μ hμ => w327929 μ hμ.1 (hμ.2.le.trans (hba.trans w934672))
      have w078103 : ∫ μ in b..a, de μ / μ ≤ ∫ μ in b..a, min (μ * f μ) s / μ :=
        intervalIntegral.integral_mono_on_of_le_Ioo hba (w729087 b a w055743.le hba w934672) (w196553 b a le_rfl hba w659569)
          fun μ hμ => by
            have h0 : 0 < μ := w055743.trans hμ.1
            refine div_le_div_of_nonneg_right (le_min (w589829 μ h0 (hμ.2.le.trans w934672)).2 ?_) h0.le
            rw [hsB]; exact hmono μ a h0 hμ.2.le
      have w277449 : ∫ μ in a..h, s / μ ≤ ∫ μ in a..h, min (μ * f μ) s / μ :=
        intervalIntegral.integral_mono_on_of_le_Ioo w659569 (w103430 s a h ha0 w659569) (w196553 a h hba w659569 le_rfl)
          fun μ hμ => div_le_div_of_nonneg_right
            (le_min (hsμ μ hμ.1.le (hμ.2.le.trans w386711)) le_rfl) (ha0.trans hμ.1).le
      have w463900 : Real.log (h / a) + Real.log (H / h) = Real.log P := by
        rw [← Real.log_mul (div_pos hh ha0).ne' (div_pos w152520 hh).ne']
        congr 1
        rw [w112074]
        field_simp
      have hc : ∫ μ in (0 : ℝ)..b, n = b * n := by simp
      rw [w483853 s a h ha0 w659569] at w277449
      nlinarith [w298746, w927716, w604681, w078103, w277449, h3, w463900, hc, hnb, w775709]
    · have w604681 : ∫ μ in (0 : ℝ)..a, de μ / μ ≤ ∫ μ in (0 : ℝ)..a, n :=
        intervalIntegral.integral_mono_on_of_le_Ioo ha0.le (w729087 0 a le_rfl ha0.le w934672)
          intervalIntegrable_const fun μ hμ => w327929 μ hμ.1 (hμ.2.le.trans w934672)
      have w277449 : ∫ μ in b..h, s / μ ≤ ∫ μ in b..h, min (μ * f μ) s / μ :=
        intervalIntegral.integral_mono_on_of_le_Ioo w514821 (w103430 s b h w055743 w514821) (w196553 b h le_rfl w514821 le_rfl)
          fun μ hμ => div_le_div_of_nonneg_right
            (le_min (hsμ μ (hab.le.trans hμ.1.le) (hμ.2.le.trans w386711)) le_rfl) (w055743.trans hμ.1).le
      rw [w483853 s b h w055743 w514821] at w277449
      have hc : ∫ μ in (0 : ℝ)..a, n = a * n := by simp
      have w164604 : s ≤ n * a := by
        rw [hsB]; nlinarith [(w589829 a ha0 w934672).2, w044520 a]
      have w463900 : Real.log (h / b) + Real.log (H / h) = Real.log P - Real.log (b / a) := by
        rw [← Real.log_mul (div_pos hh w055743).ne' (div_pos w152520 hh).ne',
          ← Real.log_div hP0.ne' (div_pos w055743 ha0).ne']
        congr 1
        rw [w112074, w749989]
        field_simp
      have hlb : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha0).2 hab.le)
      have w456038 : s * Real.log (b / a) ≤ (n * a) * Real.log (b / a) := mul_le_mul_of_nonneg_right w164604 hlb
      have w475049 : (n * a) * Real.log (b / a) ≤ (n * a) * (b / a - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos w055743 ha0)) (mul_nonneg w143865 ha0.le)
      have w303567 : (n * a) * (b / a - 1) = n * b - n * a := by field_simp
      have w721173 : s * Real.log (h / b) + s * Real.log (H / h) = s * Real.log P - s * Real.log (b / a) := by
        rw [← mul_add, w463900, mul_sub]
      nlinarith [w604681, w277449, h3, hc, hnb, w775709, w456038, w475049, w303567, w721173]
  ·
    have hR1 : 0 ≤ ∫ μ in b..h, min (μ * f μ) s / μ :=
      intervalIntegral.integral_nonneg w514821 fun μ hμ => by
        have h0 : 0 < μ := w055743.trans_le hμ.1
        exact div_nonneg (le_min (mul_nonneg h0.le (w029106 μ)) hs0) h0.le
    have w043364 : 0 ≤ ∫ μ in h..H, min μ s / μ :=
      intervalIntegral.integral_nonneg w386711 fun μ hμ => by
        have h0 : 0 < μ := hh.trans_le hμ.1
        exact div_nonneg (le_min h0.le hs0) h0.le
    have w579418 : ∀ u, 0 ≤ u → u ≤ a → u ≤ β → ∫ μ in (0 : ℝ)..u, de μ / μ ≤ 0 := by
      intro u hu hua w917572
      calc ∫ μ in (0 : ℝ)..u, de μ / μ ≤ ∫ μ in (0 : ℝ)..u, (0 : ℝ) :=
            intervalIntegral.integral_mono_on_of_le_Ioo hu (w729087 0 u le_rfl hu (hua.trans w934672))
              intervalIntegrable_const fun μ hμ => by
                have h0 : 0 < μ := hμ.1
                have := (w589829 μ h0 (hμ.2.le.trans (hua.trans w934672))).2
                rw [w509041 μ (hμ.2.trans_le w917572), mul_zero] at this
                exact div_nonpos_of_nonpos_of_nonneg this h0.le
        _ = 0 := by simp
    have hL : ∫ μ in (0 : ℝ)..a, de μ / μ ≤ ϑ * Real.log (H / β) := by
      rcases le_or_gt a β with w645343 | w524668
      · exact (w579418 a ha0.le le_rfl w645343).trans w775709
      · have split := intervalIntegral.integral_add_adjacent_intervals
          (w729087 0 β le_rfl hβ.le (w524668.le.trans w934672)) (w729087 β a hβ.le w524668.le w934672)
        have w583709 : ∫ μ in β..a, de μ / μ ≤ ∫ μ in β..a, ϑ / μ :=
          intervalIntegral.integral_mono_on_of_le_Ioo w524668.le (w729087 β a hβ.le w524668.le w934672)
            (w103430 ϑ β a hβ w524668.le) fun μ hμ => div_le_div_of_nonneg_right
              ((hmono μ a (hβ.trans hμ.1) hμ.2.le).trans w479579) (hβ.trans hμ.1).le
        rw [w483853 ϑ β a hβ w524668.le] at w583709
        have w463900 : Real.log (a / β) ≤ Real.log (H / β) :=
          Real.log_le_log (div_pos ha0 hβ) (div_le_div_of_nonneg_right w934672 hβ.le)
        nlinarith [w579418 β hβ.le w524668.le le_rfl, split, w583709, mul_le_mul_of_nonneg_left w463900 w370961]
    have h4 : 0 ≤ 4 * n * h / P := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) w143865) hh.le) hP0.le
    rw [w862527, zero_mul, sub_zero]
    rw [w862527] at hR1 w043364
    linarith

end w883580
