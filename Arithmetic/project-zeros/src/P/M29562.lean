module
public import P.M35826

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v307400.w524470
open w883580 w883580.Cone w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem w837177 {a c : ℕ → ℝ → ℝ≥0} (hca : ∀ m, ∀ μ ∈ v383305 p, c m μ ≤ a m μ) {lo hi : ℝ≥0} (hlo : 1 ≤ lo)
    (hhi : (hi : ℝ) ≤ 19 / 10 * lo) (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ 2 * v376252 p n (w518974 k a c) (w518974 k a c) ≤ n * hi ^ 2 * Real.log 2 := by
  haveI : IsFiniteMeasure (w099946 p) := w357961.w560388.w478601.w059650
  have w532320 : (0 : ℝ) < k := by exact_mod_cast hk
  have w971163 : (0 : ℝ) < lo := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hlo)
  have w206306 : (1 : ℝ) ≤ lo := by exact_mod_cast hlo
  have hm : w099946 p (Set.Icc (lo : ℝ) hi) ≤ ENNReal.ofReal (Real.log 2) := by
    unfold w099946
    rw [withDensity_apply _ measurableSet_Icc]
    have hint : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Icc (lo : ℝ) hi) :=
      (continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (lo : ℝ) hi) =>
        (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc
    calc ∫⁻ μ in Set.Icc (lo : ℝ) hi, ENNReal.ofReal μ⁻¹ ∂volume.restrict (Set.Ico (1 : ℝ) p)
        ≤ ∫⁻ μ in Set.Icc (lo : ℝ) hi, ENNReal.ofReal μ⁻¹ :=
          lintegral_mono' (Measure.restrict_mono subset_rfl Measure.restrict_le_self) le_rfl
      _ = ENNReal.ofReal (∫ μ in Set.Icc (lo : ℝ) hi, μ⁻¹) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint]
          refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
          exact inv_nonneg.2 (by linarith [hμ.1])
      _ ≤ ENNReal.ofReal (Real.log 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rcases le_or_gt (lo : ℝ) hi with hle | hlt
          · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
              integral_inv_of_pos w971163 (by linarith)]
            refine Real.log_le_log (div_pos (by linarith) w971163) ?_
            rw [div_le_iff₀ w971163]
            linarith
          · rw [Set.Icc_eq_empty (not_le.2 hlt), Measure.restrict_empty, integral_zero_measure]
            exact Real.log_nonneg (by norm_num)
  have w670618 : (w099946 p).real (Set.Icc (lo : ℝ) hi) ≤ Real.log 2 :=
    ENNReal.toReal_le_of_le_ofReal (Real.log_nonneg (by norm_num)) hm
  unfold v376252
  rw [Finset.mul_sum]
  have hn : (n : ℝ) * hi ^ 2 * Real.log 2 = ∑ _i ∈ Finset.range n, ((hi : ℝ) ^ 2 * Real.log 2) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hn]
  refine Finset.sum_le_sum fun i _ => ?_
  set t := w518974 k a c i with ht
  have w167635 : ∀ μ, (k : ℝ) ^ 2 * ((v036057 p t μ : ℝ) * (v036057 p t μ : ℝ)) ≤
      (Set.Icc (lo : ℝ) hi).indicator (fun _ => (hi : ℝ) ^ 2) μ := by
    intro μ
    have w128787 : 0 ≤ (Set.Icc (lo : ℝ) hi).indicator (fun _ => (hi : ℝ) ^ 2) μ :=
      Set.indicator_nonneg (fun _ _ => sq_nonneg _) μ
    by_cases w743437 : μ ∈ v383305 p
    · have hμ := w883580.Cone.w724165.w083076 w743437
      have w469651 : v036057 p t μ = t μ := Set.indicator_of_mem w743437 _
      rw [w469651]
      by_cases hac : a i μ = c i μ
      · have h0 : t μ = 0 := by simp only [ht, w518974, hac, if_true]
        simp [h0, w128787]
      · have h1 : (t μ : ℝ) = μ / k := by
          simp only [ht, w518974, hac, if_false, NNReal.coe_div, NNReal.coe_natCast,
            Real.coe_toNNReal μ hμ.le]
        have ha0 : a i μ ≠ 0 := by
          intro h0
          have := hca i μ w743437
          rw [h0, nonpos_iff_eq_zero] at this
          exact hac (h0.trans this.symm)
        obtain ⟨hl, hh⟩ := hsupp i μ ha0
        rw [Set.indicator_of_mem (show μ ∈ Set.Icc (lo : ℝ) hi from ⟨hl, hh⟩), h1]
        have : (k : ℝ) ^ 2 * (μ / k * (μ / k)) = μ ^ 2 := by field_simp
        rw [this]
        exact pow_le_pow_left₀ hμ.le hh 2
    · have w469651 : v036057 p t μ = 0 := Set.indicator_of_notMem w743437 _
      simp [w469651, w128787]
  unfold w025060
  rw [← integral_const_mul]
  calc ∫ μ, (k : ℝ) ^ 2 * ((v036057 p t μ : ℝ) * (v036057 p t μ : ℝ)) ∂w099946 p
      ≤ ∫ μ, (Set.Icc (lo : ℝ) hi).indicator (fun _ => (hi : ℝ) ^ 2) μ ∂w099946 p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
          ((integrable_const _).indicator measurableSet_Icc) (Filter.Eventually.of_forall w167635)
    _ = (w099946 p).real (Set.Icc (lo : ℝ) hi) * (hi : ℝ) ^ 2 := by
        rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
    _ ≤ (hi : ℝ) ^ 2 * Real.log 2 := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left w670618 (sq_nonneg _)

end w920300.v307400.w524470
