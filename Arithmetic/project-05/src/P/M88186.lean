module
public import P.M76998

public section

namespace w387988

open Real MeasureTheory Set
open scoped ENNReal

private noncomputable def w944383 (ρ : ℝ) : ℝ → ℝ := (Iic ρ).indicator fun r ↦ r⁻¹

private noncomputable def w412051 (α β : ℝ) : ℝ → ℝ := (Ioc α β).indicator fun r ↦ (r ^ 2)⁻¹

private noncomputable def w491077 (β : ℝ) : ℝ → ℝ := (Ioi β).indicator fun r ↦ (r ^ 3)⁻¹

private lemma w944153 {f : ℝ → ℝ≥0∞} (hf : Measurable f) (c : ℂ) :
    ∫⁻ x : ℂ, f ‖x - c‖ =
      ENNReal.ofReal (2 * π) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * f r := by
  rw [lintegral_sub_right_eq_self (fun x : ℂ ↦ f ‖x‖) c,
    ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  have hs : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := measurableSet_Ioi.prod measurableSet_Ioo
  rw [setLIntegral_congr_fun hs (g := fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * f p.1) ?_]
  · have hm : Measurable fun r : ℝ ↦ ENNReal.ofReal r * f r := ENNReal.measurable_ofReal.mul hf
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * f p.1)
        (hm.comp measurable_fst).aemeasurable]
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
    rw [lintegral_mul_const _ hm, show π - -π = 2 * π by ring, mul_comm]
  · rintro p ⟨hp, -⟩
    simp only [Complex.norm_polarCoord_symm, abs_of_pos (show (0 : ℝ) < p.1 from hp), smul_eq_mul]

private lemma w538083 (ρ : ℝ) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * ENNReal.ofReal (w944383 ρ r) = ENNReal.ofReal ρ := by
  rw [setLIntegral_congr_fun measurableSet_Ioi (g := (Iic ρ).indicator 1) ?_,
    lintegral_indicator_one measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
    Iic_inter_Ioi, Real.volume_Ioc, sub_zero]
  intro r (hr : 0 < r)
  by_cases h : r ≤ ρ
  · simp [w944383, h, ← ENNReal.ofReal_mul hr.le, hr.ne']
  · simp [w944383, h]

private lemma w301312 {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * ENNReal.ofReal (w412051 α β r) =
      ENNReal.ofReal (log (β / α)) := by
  have hβ : 0 < β := hα.trans_le hαβ
  rw [setLIntegral_congr_fun measurableSet_Ioi
    (g := (Ioc α β).indicator fun r ↦ ENNReal.ofReal r⁻¹) ?_,
    lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Ioc_inter_Ioi, max_eq_left hα.le, ← integral_inv_of_pos hα hβ,
    intervalIntegral.integral_of_le hαβ, ofReal_integral_eq_lintegral_ofReal]
  · refine (intervalIntegral.intervalIntegrable_inv (fun x hx ↦ ?_) continuousOn_id).1
    rw [uIcc_of_le hαβ] at hx
    exact (hα.trans_le hx.1).ne'
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_
    exact inv_nonneg.2 (hα.trans hr.1).le
  · intro r (hr : 0 < r)
    by_cases h : r ∈ Ioc α β
    · simp only [w412051, indicator_of_mem h, ← ENNReal.ofReal_mul hr.le]
      congr 1
      field_simp
    · simp [w412051, h]

private lemma w515217 {β : ℝ} (hβ : 0 < β) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * ENNReal.ofReal (w491077 β r) =
      ENNReal.ofReal β⁻¹ := by
  rw [setLIntegral_congr_fun measurableSet_Ioi
    (g := (Ioi β).indicator fun r ↦ ENNReal.ofReal (r ^ (-2 : ℝ))) ?_,
    lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Ioi_inter_Ioi, max_eq_left hβ.le, ← ofReal_integral_eq_lintegral_ofReal,
    integral_Ioi_rpow_of_lt (by norm_num) hβ]
  · congr 1
    norm_num [Real.rpow_neg_one]
  · exact integrableOn_Ioi_rpow_of_lt (by norm_num) hβ
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_
    exact Real.rpow_nonneg (hβ.trans hr).le _
  · intro r (hr : 0 < r)
    by_cases h : r ∈ Ioi β
    · simp only [w491077, indicator_of_mem h, ← ENNReal.ofReal_mul hr.le]
      congr 1
      rw [Real.rpow_neg hr.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    · simp [w491077, h]

private lemma w688795 (ρ : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ w944383 ρ r := by
  rw [w944383, indicator_apply]
  split_ifs <;> first | exact inv_nonneg.2 hr | exact le_rfl

private lemma w438108 (α β r : ℝ) : 0 ≤ w412051 α β r := by
  rw [w412051, indicator_apply]
  split_ifs <;> first | exact inv_nonneg.2 (sq_nonneg r) | exact le_rfl

private lemma w226181 (β : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ w491077 β r := by
  rw [w491077, indicator_apply]
  split_ifs <;> first | exact inv_nonneg.2 (pow_nonneg hr 3) | exact le_rfl

private lemma w755116 {a b c x : ℂ} {D : ℝ} (hδ : 0 < ‖a - b‖) (w321252 : ‖a - b‖ ≤ D)
    (hca : D / 2 ≤ ‖c - a‖) (hcb : D / 2 ≤ ‖c - b‖) (w890183 : ‖c - a‖ ≤ D) :
    ‖4 * (x - a) * (x - b) * (x - c)‖⁻¹ ≤
      w491077 (4 * D) ‖x - a‖ + 4 / D ^ 2 * w944383 (D / 4) ‖x - c‖ +
      1 / (D * ‖a - b‖) * w944383 (2 * ‖a - b‖) ‖x - a‖ +
      1 / (D * ‖a - b‖) * w944383 (3 * ‖a - b‖) ‖x - b‖ +
      2 / D * w412051 (2 * ‖a - b‖) (4 * D) ‖x - a‖ := by
  have hD : 0 < D := hδ.trans_le w321252
  have hnorm : ‖4 * (x - a) * (x - b) * (x - c)‖ = 4 * ‖x - a‖ * ‖x - b‖ * ‖x - c‖ := by
    simp only [norm_mul]
    norm_num
  rw [hnorm]
  set δ := ‖a - b‖
  have h1 : ‖x - a‖ ≤ ‖x - b‖ + δ := by
    calc ‖x - a‖ = ‖(x - b) + (b - a)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖x - b‖ + ‖b - a‖ := norm_add_le _ _
      _ = ‖x - b‖ + δ := by rw [norm_sub_rev b a]
  have h2 : ‖x - b‖ ≤ ‖x - a‖ + δ := by
    calc ‖x - b‖ = ‖(x - a) + (a - b)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖x - a‖ + δ := norm_add_le _ _
  have h3 : ‖c - a‖ ≤ ‖x - a‖ + ‖x - c‖ := by
    calc ‖c - a‖ = ‖(x - a) - (x - c)‖ := by rw [sub_sub_sub_cancel_left]
      _ ≤ ‖x - a‖ + ‖x - c‖ := norm_sub_le _ _
  have h4 : ‖c - b‖ ≤ ‖x - b‖ + ‖x - c‖ := by
    calc ‖c - b‖ = ‖(x - b) - (x - c)‖ := by rw [sub_sub_sub_cancel_left]
      _ ≤ ‖x - b‖ + ‖x - c‖ := norm_sub_le _ _
  have h5 : ‖x - a‖ ≤ ‖x - c‖ + ‖c - a‖ := by
    calc ‖x - a‖ = ‖(x - c) + (c - a)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖x - c‖ + ‖c - a‖ := norm_add_le _ _
  have w911673 : δ ≤ ‖x - a‖ + ‖x - b‖ := by
    calc δ = ‖(x - b) - (x - a)‖ := by rw [sub_sub_sub_cancel_left]
      _ ≤ ‖x - b‖ + ‖x - a‖ := norm_sub_le _ _
      _ = ‖x - a‖ + ‖x - b‖ := add_comm _ _
  set u := ‖x - a‖
  set v := ‖x - b‖
  set w := ‖x - c‖
  have hu : 0 ≤ u := norm_nonneg _
  have w573381 : 0 ≤ v := norm_nonneg _
  have hw : 0 ≤ w := norm_nonneg _
  have p1 := w226181 (4 * D) hu
  have p2 : 0 ≤ 4 / D ^ 2 * w944383 (D / 4) w := mul_nonneg (by positivity) (w688795 _ hw)
  have w042049 : 0 ≤ 1 / (D * δ) * w944383 (2 * δ) u :=
    mul_nonneg (by positivity) (w688795 _ hu)
  have w182631 : 0 ≤ 1 / (D * δ) * w944383 (3 * δ) v :=
    mul_nonneg (by positivity) (w688795 _ w573381)
  have w682313 : 0 ≤ 2 / D * w412051 (2 * δ) (4 * D) u :=
    mul_nonneg (by positivity) (w438108 _ _ _)
  rcases eq_or_lt_of_le hu with hu0 | hu0
  · have : (4 * u * v * w)⁻¹ = 0 := by rw [← hu0]; simp
    linarith
  rcases eq_or_lt_of_le w573381 with w961853 | w961853
  · have : (4 * u * v * w)⁻¹ = 0 := by rw [← w961853]; simp
    linarith
  rcases eq_or_lt_of_le hw with hw0 | hw0
  · have : (4 * u * v * w)⁻¹ = 0 := by rw [← hw0]; simp
    linarith
  by_cases hA : w ≤ D / 4
  · have e2 : w944383 (D / 4) w = w⁻¹ := indicator_of_mem (show w ∈ Iic (D / 4) from hA) _
    have key : (4 * u * v * w)⁻¹ ≤ 4 / D ^ 2 * w944383 (D / 4) w := by
      rw [e2, show 4 / D ^ 2 * w⁻¹ = (4 * (D / 4) * (D / 4) * w)⁻¹ by field_simp]
      refine inv_anti₀ (by positivity) ?_
      have : D / 4 ≤ u := by linarith
      have : D / 4 ≤ v := by linarith
      gcongr
    linarith
  push Not at hA
  by_cases hB : 4 * D < u
  · have e1 : w491077 (4 * D) u = (u ^ 3)⁻¹ := indicator_of_mem (show u ∈ Ioi (4 * D) from hB) _
    have key : (4 * u * v * w)⁻¹ ≤ w491077 (4 * D) u := by
      rw [e1]
      refine inv_anti₀ (by positivity) ?_
      have hv' : 3 * u / 4 ≤ v := by linarith
      have hw' : 3 * u / 4 ≤ w := by linarith
      calc u ^ 3 ≤ 4 * u * (3 * u / 4) * (3 * u / 4) := by nlinarith [pow_pos hu0 3]
        _ ≤ 4 * u * v * w := by gcongr
    linarith
  push Not at hB
  have w188873 : D * u * v ≤ 4 * u * v * w := by
    have : 0 ≤ u * v := by positivity
    nlinarith
  have w024611 : (4 * u * v * w)⁻¹ ≤ (D * u * v)⁻¹ := inv_anti₀ (by positivity) w188873
  by_cases hC : u ≤ 2 * δ
  · have w694113 : w944383 (2 * δ) u = u⁻¹ := indicator_of_mem (show u ∈ Iic (2 * δ) from hC) _
    have w033666 : w944383 (3 * δ) v = v⁻¹ :=
      indicator_of_mem (show v ∈ Iic (3 * δ) from by simp only [mem_Iic]; linarith) _
    have key : (D * u * v)⁻¹ ≤
        1 / (D * δ) * w944383 (2 * δ) u + 1 / (D * δ) * w944383 (3 * δ) v := by
      rw [w694113, w033666, ← mul_add, inv_add_inv hu0.ne' w961853.ne', one_div, ← div_eq_inv_mul,
        div_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have w804741 : δ ≤ u + v := by linarith
      have : 0 ≤ D * u * v := by positivity
      nlinarith
    linarith
  push Not at hC
  have w574061 : w412051 (2 * δ) (4 * D) u = (u ^ 2)⁻¹ :=
    indicator_of_mem (show u ∈ Ioc (2 * δ) (4 * D) from ⟨hC, hB⟩) _
  have key : (D * u * v)⁻¹ ≤ 2 / D * w412051 (2 * δ) (4 * D) u := by
    rw [w574061, show 2 / D * (u ^ 2)⁻¹ = (D * u * (u / 2))⁻¹ by field_simp]
    refine inv_anti₀ (by positivity) ?_
    have : u / 2 ≤ v := by linarith
    gcongr
  linarith

private lemma w590409 {g : ℝ → ℝ} (hg : Measurable g) (K v : ℝ) (c : ℂ)
    (hK : 0 ≤ K) (w573381 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * ENNReal.ofReal (g r) =
      ENNReal.ofReal v) :
    ∫⁻ x : ℂ, ENNReal.ofReal K * ENNReal.ofReal (g ‖x - c‖) =
      ENNReal.ofReal (K * (2 * π * v)) := by
  have hm : Measurable fun r ↦ ENNReal.ofReal (g r) := ENNReal.measurable_ofReal.comp hg
  have := w944153 hm c
  have hm' : Measurable fun x : ℂ ↦ ENNReal.ofReal (g ‖x - c‖) :=
    hm.comp (measurable_norm.comp (measurable_id.sub_const c))
  rw [lintegral_const_mul _ hm', this, w573381, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hK]

private lemma w424343 {a b c : ℂ} {D : ℝ} (hδ : 0 < ‖a - b‖) (w321252 : ‖a - b‖ ≤ D)
    (hca : D / 2 ≤ ‖c - a‖) (hcb : D / 2 ≤ ‖c - b‖) (w890183 : ‖c - a‖ ≤ D) :
    ∫⁻ x : ℂ, ENNReal.ofReal ‖4 * (x - a) * (x - b) * (x - c)‖⁻¹ ≤
      ENNReal.ofReal (16 * π * (1 + log (D / ‖a - b‖)) / D) := by
  have hD : 0 < D := hδ.trans_le w321252
  set δ := ‖a - b‖ with w930953
  have w098071 : ∀ ρ, Measurable (w944383 ρ) := fun ρ ↦ measurable_inv.indicator measurableSet_Iic
  have w636913 : Measurable (w412051 (2 * δ) (4 * D)) :=
    (measurable_id.pow_const 2).inv.indicator measurableSet_Ioc
  have w377402 : Measurable (w491077 (4 * D)) :=
    (measurable_id.pow_const 3).inv.indicator measurableSet_Ioi
  have w717005 : ∀ {g : ℝ → ℝ}, Measurable g → ∀ (K : ℝ) (p : ℂ),
      Measurable fun x : ℂ ↦ ENNReal.ofReal K * ENNReal.ofReal (g ‖x - p‖) := fun hg K p ↦
    measurable_const.mul
      (ENNReal.measurable_ofReal.comp (hg.comp (measurable_norm.comp (measurable_id.sub_const p))))
  have w456038 : 0 ≤ 4 / D ^ 2 := by positivity
  have w475049 : 0 ≤ 1 / (D * δ) := by positivity
  have w303567 : 0 ≤ 2 / D := by positivity
  calc ∫⁻ x : ℂ, ENNReal.ofReal ‖4 * (x - a) * (x - b) * (x - c)‖⁻¹
      ≤ ∫⁻ x : ℂ, (ENNReal.ofReal 1 * ENNReal.ofReal (w491077 (4 * D) ‖x - a‖) +
          ENNReal.ofReal (4 / D ^ 2) * ENNReal.ofReal (w944383 (D / 4) ‖x - c‖) +
          ENNReal.ofReal (1 / (D * δ)) * ENNReal.ofReal (w944383 (2 * δ) ‖x - a‖) +
          ENNReal.ofReal (1 / (D * δ)) * ENNReal.ofReal (w944383 (3 * δ) ‖x - b‖) +
          ENNReal.ofReal (2 / D) * ENNReal.ofReal (w412051 (2 * δ) (4 * D) ‖x - a‖)) := by
        refine lintegral_mono fun x ↦ ?_
        refine (ENNReal.ofReal_le_ofReal (w755116 hδ w321252 hca hcb w890183)).trans_eq ?_
        rw [ENNReal.ofReal_add, ENNReal.ofReal_add, ENNReal.ofReal_add, ENNReal.ofReal_add,
          ENNReal.ofReal_mul w456038, ENNReal.ofReal_mul w475049, ENNReal.ofReal_mul w475049,
          ENNReal.ofReal_mul w303567, ENNReal.ofReal_one, one_mul]
        all_goals
          have w087246 := w226181 (4 * D) (norm_nonneg (x - a))
          have w105579 := mul_nonneg w456038 (w688795 (D / 4) (norm_nonneg (x - c)))
          have w358612 := mul_nonneg w475049 (w688795 (2 * δ) (norm_nonneg (x - a)))
          have w862949 := mul_nonneg w475049 (w688795 (3 * δ) (norm_nonneg (x - b)))
          have w343697 := mul_nonneg w303567 (w438108 (2 * δ) (4 * D) ‖x - a‖)
          try rw [← w930953]
          linarith
    _ = ENNReal.ofReal (1 * (2 * π * (4 * D)⁻¹)) + ENNReal.ofReal (4 / D ^ 2 * (2 * π * (D / 4))) +
          ENNReal.ofReal (1 / (D * δ) * (2 * π * (2 * δ))) +
          ENNReal.ofReal (1 / (D * δ) * (2 * π * (3 * δ))) +
          ENNReal.ofReal (2 / D * (2 * π * log (4 * D / (2 * δ)))) := by
        rw [lintegral_add_right _ (w717005 w636913 _ _), lintegral_add_right _ (w717005 (w098071 _) _ _),
          lintegral_add_right _ (w717005 (w098071 _) _ _), lintegral_add_right _ (w717005 (w098071 _) _ _),
          w590409 w377402 1 _ a zero_le_one (w515217 (by positivity)),
          w590409 (w098071 _) _ _ c w456038 (w538083 _),
          w590409 (w098071 _) _ _ a w475049 (w538083 _),
          w590409 (w098071 _) _ _ b w475049 (w538083 _),
          w590409 w636913 _ _ a w303567
            (w301312 (by positivity) (by linarith))]
    _ ≤ ENNReal.ofReal (16 * π * (1 + log (D / δ)) / D) := by
        have hL2 : log (4 * D / (2 * δ)) = log 2 + log (D / δ) := by
          rw [← log_mul two_ne_zero (by positivity)]
          congr 1
          field_simp
          ring
        have hM : 0 ≤ log (D / δ) := log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
        rw [hL2]
        generalize log (D / δ) = M at hM ⊢
        have w667311 : 0 < log 2 := log_pos one_lt_two
        have hsum : ENNReal.ofReal (1 * (2 * π * (4 * D)⁻¹) + 4 / D ^ 2 * (2 * π * (D / 4)) +
            1 / (D * δ) * (2 * π * (2 * δ)) + 1 / (D * δ) * (2 * π * (3 * δ)) +
            2 / D * (2 * π * (log 2 + M))) =
            ENNReal.ofReal (1 * (2 * π * (4 * D)⁻¹)) +
            ENNReal.ofReal (4 / D ^ 2 * (2 * π * (D / 4))) +
            ENNReal.ofReal (1 / (D * δ) * (2 * π * (2 * δ))) +
            ENNReal.ofReal (1 / (D * δ) * (2 * π * (3 * δ))) +
            ENNReal.ofReal (2 / D * (2 * π * (log 2 + M))) := by
          rw [ENNReal.ofReal_add, ENNReal.ofReal_add, ENNReal.ofReal_add, ENNReal.ofReal_add] <;>
            positivity
        rw [← hsum]
        refine ENNReal.ofReal_le_ofReal ?_
        have e : 1 * (2 * π * (4 * D)⁻¹) + 4 / D ^ 2 * (2 * π * (D / 4)) +
            1 / (D * δ) * (2 * π * (2 * δ)) + 1 / (D * δ) * (2 * π * (3 * δ)) +
            2 / D * (2 * π * (log 2 + M)) = π / D * (25 / 2 + 4 * log 2 + 4 * M) := by
          field_simp
          ring
        rw [e, show 16 * π * (1 + M) / D = π / D * (16 + 16 * M) by ring]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [Real.log_two_lt_d9]

private lemma w424888 (p q : ℂ) :
    ∃ e₁ e₂ e₃ : ℂ, e₁ + e₂ + e₃ = 0 ∧ e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = p ∧ e₁ * e₂ * e₃ = -q := by
  obtain ⟨z, hz⟩ := Complex.exists_root (f := Polynomial.C 1 * Polynomial.X ^ 3 +
    Polynomial.C 0 * Polynomial.X ^ 2 + Polynomial.C p * Polynomial.X + Polynomial.C q)
    (by rw [Polynomial.degree_cubic one_ne_zero]; norm_num)
  have hz' : z ^ 3 + p * z + q = 0 := by simpa [Polynomial.IsRoot] using hz
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (-3 * z ^ 2 - 4 * p)
  refine ⟨z, (-z + s) / 2, (-z - s) / 2, by ring, ?_, ?_⟩
  · linear_combination (1 / 4 : ℂ) * hs
  · linear_combination hz' + (z / 4) * hs

private lemma w685932 {W : WeierstrassCurve ℂ} {t : ℂ}
    (ht : t ^ 3 = W.c₄ / 48 * t + W.c₆ / 864) : ‖t‖ ^ 6 ≤ w019674 W := by
  by_contra hlt
  push Not at hlt
  have w224482 : ‖W.c₄‖ ^ 3 ≤ w019674 W := le_max_left _ _
  have w214926 : ‖W.c₆‖ ^ 2 ≤ w019674 W := le_max_right _ _
  have hn : ‖t‖ ^ 3 ≤ ‖W.c₄‖ / 48 * ‖t‖ + ‖W.c₆‖ / 864 := by
    rw [← norm_pow, ht]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, norm_div, norm_div]
    norm_num
  set r := ‖t‖
  have hr0 : 0 < r := by
    by_contra h0
    have : r = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
    rw [this] at hlt
    have : 0 ≤ ‖W.c₄‖ ^ 3 := by positivity
    linarith [show (0 : ℝ) ^ 6 = 0 by norm_num]
  have h4 : ‖W.c₄‖ < r ^ 2 := by
    by_contra h
    have h' := pow_le_pow_left₀ (by positivity) (not_lt.1 h) 3
    have : r ^ 6 = (r ^ 2) ^ 3 := by ring
    linarith
  have w911673 : ‖W.c₆‖ < r ^ 3 := by
    by_contra h
    have h' := pow_le_pow_left₀ (by positivity) (not_lt.1 h) 2
    have : r ^ 6 = (r ^ 3) ^ 2 := by ring
    linarith
  nlinarith [mul_lt_mul_of_pos_right h4 hr0, pow_pos hr0 3]

private lemma w506927 {A δ D S w819352 : ℝ} (hδ : 0 < δ) (w321252 : δ ≤ D) (w853198 : 0 < w819352)
    (w715262 : w819352 ≤ S) (w875529 : w819352 ≤ 16 * δ ^ 2 * D ^ 4) (w629156 : D ^ 6 ≤ 64 * S)
    (w886785 : S ≤ (8 * D) ^ 6) (hA : A ≤ 32 * π * (1 + log (D / δ)) / D) :
    A ≤ 1152 * π * S ^ (-(1 / 6 : ℝ)) * (1 + log (S / w819352)) := by
  have hD : 0 < D := hδ.trans_le w321252
  have hS : 0 < S := w853198.trans_le w715262
  set R := S ^ (1 / 6 : ℝ) with w726349
  have hR : 0 < R := rpow_pos_of_pos hS _
  have w540849 : R ^ 6 = S := by
    rw [w726349, ← rpow_natCast, ← rpow_mul hS.le]
    norm_num
  have w999325 : R ≤ 8 * D :=
    (pow_le_pow_iff_left₀ hR.le (by positivity) (by norm_num : (6 : ℕ) ≠ 0)).1 (w540849.trans_le w886785)
  have hL : 0 ≤ log (S / w819352) := log_nonneg ((one_le_div w853198).2 w715262)
  have w463900 : log (D / δ) ≤ 5 * log 2 + log (S / w819352) / 2 := by
    have hq : (D / δ) ^ 2 ≤ 2 ^ 10 * (S / w819352) := by
      rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) w853198]
      have := mul_le_mul_of_nonneg_left w875529 (sq_nonneg D)
      have := mul_le_mul_of_nonneg_left w629156 (show 0 ≤ 16 * δ ^ 2 by positivity)
      nlinarith
    have := log_le_log (by positivity) hq
    rw [log_pow, log_mul (by positivity) (by positivity), log_pow] at this
    push_cast at this
    linarith
  have hfac : 1 + log (D / δ) ≤ 9 / 2 * (1 + log (S / w819352)) := by
    linarith [Real.log_two_lt_d9]
  have w715598 : D⁻¹ ≤ 8 * R⁻¹ := by
    have : (8 * D)⁻¹ ≤ R⁻¹ := inv_anti₀ hR w999325
    calc D⁻¹ = 8 * (8 * D)⁻¹ := by field_simp
      _ ≤ 8 * R⁻¹ := by linarith
  have w114902 : 0 ≤ log (D / δ) := log_nonneg ((one_le_div hδ).2 w321252)
  rw [rpow_neg hS.le, ← w726349]
  calc A ≤ 32 * π * (1 + log (D / δ)) / D := hA
    _ = 32 * π * ((1 + log (D / δ)) * D⁻¹) := by ring
    _ ≤ 32 * π * ((9 / 2 * (1 + log (S / w819352))) * (8 * R⁻¹)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hfac w715598 (inv_nonneg.2 hD.le) (by linarith)
    _ = 1152 * π * R⁻¹ * (1 + log (S / w819352)) := by ring

private lemma w002042 (W : WeierstrassCurve ℂ) : ‖W.Δ‖ ≤ w019674 W := by
  have h := congrArg norm W.c_relation
  rw [norm_mul] at h
  norm_num at h
  have := norm_sub_le (W.c₄ ^ 3) (W.c₆ ^ 2)
  rw [norm_pow, norm_pow, ← h] at this
  have : ‖W.c₄‖ ^ 3 ≤ w019674 W := le_max_left _ _
  have : ‖W.c₆‖ ^ 2 ≤ w019674 W := le_max_right _ _
  linarith [norm_nonneg W.Δ]

private lemma w999388 {W : WeierstrassCurve ℂ} {m a b c : ℂ}
    (w667676 : ∀ x, w526547 W x = 4 * (x - (m + a)) * (x - (m + b)) * (x - (m + c)))
    (hδ : 0 < ‖a - b‖) (hab : ‖a - b‖ ≤ ‖a - c‖) (hab' : ‖a - b‖ ≤ ‖b - c‖) :
    w019722 W ≤
      32 * π * (1 + log (max ‖c - a‖ ‖c - b‖ / ‖a - b‖)) / max ‖c - a‖ ‖c - b‖ := by
  have w697829 : ‖c - b‖ ≤ ‖c - a‖ + ‖a - b‖ := norm_sub_le_norm_sub_add_norm_sub c a b
  have w680346 : ‖c - a‖ ≤ ‖c - b‖ + ‖b - a‖ := norm_sub_le_norm_sub_add_norm_sub c b a
  rw [norm_sub_rev a c] at hab
  rw [norm_sub_rev b c] at hab'
  rw [norm_sub_rev b a] at w680346
  have w890183 : ‖c - a‖ ≤ max ‖c - a‖ ‖c - b‖ := le_max_left _ _
  have w321252 : ‖a - b‖ ≤ max ‖c - a‖ ‖c - b‖ := hab.trans w890183
  have hD : 0 < max ‖c - a‖ ‖c - b‖ := hδ.trans_le w321252
  have hca : max ‖c - a‖ ‖c - b‖ / 2 ≤ ‖c - a‖ := by
    have : max ‖c - a‖ ‖c - b‖ ≤ 2 * ‖c - a‖ :=
      max_le (by linarith [norm_nonneg (c - a)]) (by linarith)
    linarith
  have hcb : max ‖c - a‖ ‖c - b‖ / 2 ≤ ‖c - b‖ := by
    have : max ‖c - a‖ ‖c - b‖ ≤ 2 * ‖c - b‖ :=
      max_le (by linarith) (by linarith [norm_nonneg (c - b)])
    linarith
  have hp : ∀ u v : ℂ, m + u - (m + v) = u - v := fun u v ↦ by ring
  have hint := w424343 (a := m + a) (b := m + b) (c := m + c)
    (D := max ‖c - a‖ ‖c - b‖) (by rwa [hp]) (by rwa [hp]) (by rwa [hp]) (by rwa [hp])
    (by rwa [hp])
  rw [hp] at hint
  have w114902 : 0 ≤ log (max ‖c - a‖ ‖c - b‖ / ‖a - b‖) := log_nonneg ((one_le_div hδ).2 w321252)
  have w990265 : (fun x ↦ ‖w526547 W x‖⁻¹) =
      fun x ↦ ‖4 * (x - (m + a)) * (x - (m + b)) * (x - (m + c))‖⁻¹ :=
    funext fun x ↦ by rw [w667676]
  have hmeas : Measurable fun x : ℂ ↦ ‖4 * (x - (m + a)) * (x - (m + b)) * (x - (m + c))‖⁻¹ := by
    fun_prop
  rw [w019722, w990265, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x ↦ inv_nonneg.2 (norm_nonneg _)) hmeas.aestronglyMeasurable]
  have := ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (mul_nonneg (by positivity) (by linarith)) hD.le) hint
  rw [show 32 * π * (1 + log (max ‖c - a‖ ‖c - b‖ / ‖a - b‖)) / max ‖c - a‖ ‖c - b‖ =
    2 * (16 * π * (1 + log (max ‖c - a‖ ‖c - b‖ / ‖a - b‖)) / max ‖c - a‖ ‖c - b‖) by ring]
  linarith

private lemma w061982 {W : WeierstrassCurve ℂ} {a b c : ℂ}
    (hsum : a + b + c = 0) (w148024 : W.c₄ = -48 * (a * b + a * c + b * c))
    (w833170 : W.c₆ = 864 * (a * b * c)) (hab : ‖a - b‖ ≤ ‖a - c‖) :
    ‖W.Δ‖ ≤ 16 * ‖a - b‖ ^ 2 * max ‖c - a‖ ‖c - b‖ ^ 4 ∧
      max ‖c - a‖ ‖c - b‖ ^ 6 ≤ 64 * w019674 W ∧
      w019674 W ≤ (8 * max ‖c - a‖ ‖c - b‖) ^ 6 := by
  have hc : c = -a - b := by linear_combination hsum
  have w721516 : W.Δ = 16 * ((a - b) * (c - a) * (c - b)) ^ 2 := by
    have h := W.c_relation
    rw [w148024, w833170, hc] at h
    rw [hc]
    linear_combination h / 1728
  rw [norm_sub_rev a c] at hab
  set D := max ‖c - a‖ ‖c - b‖ with w134855
  have w890183 : ‖c - a‖ ≤ D := le_max_left _ _
  have w280027 : ‖c - b‖ ≤ D := le_max_right _ _
  have hD0 : 0 ≤ D := (norm_nonneg _).trans w890183
  refine ⟨?_, ?_, ?_⟩
  · rw [w721516, norm_mul, norm_pow, norm_mul, norm_mul]
    norm_num
    calc 16 * (‖a - b‖ * ‖c - a‖ * ‖c - b‖) ^ 2 ≤ 16 * (‖a - b‖ * D * D) ^ 2 := by gcongr
      _ = 16 * ‖a - b‖ ^ 2 * D ^ 4 := by ring
  · have hS0 : 0 ≤ w019674 W := (pow_nonneg (norm_nonneg _) 3).trans (le_max_left _ _)
    set R := w019674 W ^ (1 / 6 : ℝ) with w726349
    have w221876 : 0 ≤ R := rpow_nonneg hS0 _
    have w540849 : R ^ 6 = w019674 W := by
      rw [w726349, ← rpow_natCast, ← rpow_mul hS0]
      norm_num
    have hle : ∀ t : ℂ, t ^ 3 = W.c₄ / 48 * t + W.c₆ / 864 → ‖t‖ ≤ R := fun t ht ↦
      (pow_le_pow_iff_left₀ (norm_nonneg _) w221876 (by norm_num : (6 : ℕ) ≠ 0)).1
        ((w685932 ht).trans_eq w540849.symm)
    have ha := hle a (by rw [w148024, w833170]; linear_combination a ^ 2 * hsum)
    have hb := hle b (by rw [w148024, w833170]; linear_combination b ^ 2 * hsum)
    have hc' := hle c (by rw [w148024, w833170]; linear_combination c ^ 2 * hsum)
    have w635792 : D ≤ 2 * R :=
      max_le (by linarith [norm_sub_le c a]) (by linarith [norm_sub_le c b])
    have := pow_le_pow_left₀ hD0 w635792 6
    rw [← w540849]
    linarith [show (2 * R) ^ 6 = 64 * R ^ 6 by ring]
  · have h3a : ‖a‖ ≤ 2 * D / 3 := by
      have e' : 3 * a = (a - b) - (c - a) := by linear_combination hsum
      have := norm_sub_le (a - b) (c - a)
      rw [← e', norm_mul] at this
      norm_num at this
      linarith
    have w233372 : ‖b‖ ≤ 2 * D / 3 := by
      have e : 3 * b = -(a - b) - (c - b) := by linear_combination hsum
      have := norm_sub_le (-(a - b)) (c - b)
      rw [← e, norm_mul, norm_neg] at this
      norm_num at this
      linarith
    have w300559 : ‖c‖ ≤ 2 * D / 3 := by
      have e : 3 * c = (c - a) + (c - b) := by linear_combination hsum
      have := norm_add_le (c - a) (c - b)
      rw [← e, norm_mul] at this
      norm_num at this
      linarith
    have n0 : 0 ≤ 2 * D / 3 := by positivity
    have pab := mul_le_mul h3a w233372 (norm_nonneg _) n0
    have pac := mul_le_mul h3a w300559 (norm_nonneg _) n0
    have w554610 := mul_le_mul w233372 w300559 (norm_nonneg _) n0
    have w016369 := mul_le_mul pab w300559 (norm_nonneg _) (mul_nonneg n0 n0)
    have w147508 : ‖W.c₄‖ ≤ (8 * D) ^ 2 := by
      have : ‖a * b + a * c + b * c‖ ≤ ‖a‖ * ‖b‖ + ‖a‖ * ‖c‖ + ‖b‖ * ‖c‖ := by
        simpa only [norm_mul] using norm_add₃_le (a := a * b) (b := a * c) (c := b * c)
      rw [w148024, norm_mul]
      norm_num
      nlinarith
    have w424907 : ‖W.c₆‖ ≤ (8 * D) ^ 3 := by
      rw [w833170, norm_mul, norm_mul, norm_mul]
      norm_num
      nlinarith
    refine max_le ?_ ?_
    · calc ‖W.c₄‖ ^ 3 ≤ ((8 * D) ^ 2) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) w147508 3
        _ = (8 * D) ^ 6 := by ring
    · calc ‖W.c₆‖ ^ 2 ≤ ((8 * D) ^ 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) w424907 2
        _ = (8 * D) ^ 6 := by ring

private lemma w075587 {W : WeierstrassCurve ℂ} (hΔ : W.Δ ≠ 0) {m a b c : ℂ}
    (hsum : a + b + c = 0) (w148024 : W.c₄ = -48 * (a * b + a * c + b * c))
    (w833170 : W.c₆ = 864 * (a * b * c))
    (w667676 : ∀ x, w526547 W x = 4 * (x - (m + a)) * (x - (m + b)) * (x - (m + c)))
    (hab : ‖a - b‖ ≤ ‖a - c‖) (hab' : ‖a - b‖ ≤ ‖b - c‖) :
    w019722 W ≤ 1152 * π * w019674 W ^ (-(1 / 6 : ℝ)) * (1 + log (w019674 W / ‖W.Δ‖)) := by
  obtain ⟨w875529, w629156, w886785⟩ := w061982 hsum w148024 w833170 hab
  have w853198 : 0 < ‖W.Δ‖ := norm_pos_iff.2 hΔ
  have hδ : 0 < ‖a - b‖ := by
    by_contra h
    have h0 : ‖a - b‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [h0] at w875529
    norm_num at w875529
    exact hΔ w875529
  have w321252 : ‖a - b‖ ≤ max ‖c - a‖ ‖c - b‖ :=
    (hab.trans_eq (norm_sub_rev a c)).trans (le_max_left _ _)
  exact w506927 hδ w321252 w853198 (w002042 W) w875529 w629156 w886785
    (w999388 w667676 hδ hab hab')

private lemma w922317 {W : WeierstrassCurve ℂ} {e₁ e₂ e₃ : ℂ}
    (hsum : e₁ + e₂ + e₃ = 0) (h2 : e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = -W.c₄ / 48)
    (h3 : e₁ * e₂ * e₃ = -(-W.c₆ / 864)) (x : ℂ) :
    w526547 W x =
      4 * (x - (-W.b₂ / 12 + e₁)) * (x - (-W.b₂ / 12 + e₂)) * (x - (-W.b₂ / 12 + e₃)) := by
  have w485701 : W.c₄ = W.b₂ ^ 2 - 24 * W.b₄ := rfl
  have w644158 : W.c₆ = -W.b₂ ^ 3 + 36 * W.b₂ * W.b₄ - 216 * W.b₆ := rfl
  simp only [w526547]
  linear_combination (4 * (x + W.b₂ / 12) ^ 2) * hsum + (-4 * (x + W.b₂ / 12)) * h2 + 4 * h3 +
    ((x + W.b₂ / 12) / 12) * w485701 + (1 / 216 : ℂ) * w644158
theorem w591675 : w021046 := by
  intro W hΔ
  obtain ⟨e₁, e₂, e₃, hsum, h2, h3⟩ := w424888 (-W.c₄ / 48) (-W.c₆ / 864)
  have w148024 : W.c₄ = -48 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃) := by linear_combination 48 * h2
  have w833170 : W.c₆ = 864 * (e₁ * e₂ * e₃) := by linear_combination -864 * h3
  have w667676 := w922317 hsum h2 h3
  have K₁ : ‖e₁ - e₂‖ ≤ ‖e₁ - e₃‖ → ‖e₁ - e₂‖ ≤ ‖e₂ - e₃‖ → _ :=
    w075587 (m := -W.b₂ / 12) hΔ hsum w148024 w833170 w667676
  have K₂ : ‖e₁ - e₃‖ ≤ ‖e₁ - e₂‖ → ‖e₁ - e₃‖ ≤ ‖e₃ - e₂‖ → _ :=
    w075587 (m := -W.b₂ / 12) (a := e₁) (b := e₃) (c := e₂) hΔ
      (by linear_combination hsum) (by linear_combination w148024)
      (by linear_combination w833170) (fun x ↦ by rw [w667676]; ring)
  have K₃ : ‖e₂ - e₃‖ ≤ ‖e₂ - e₁‖ → ‖e₂ - e₃‖ ≤ ‖e₃ - e₁‖ → _ :=
    w075587 (m := -W.b₂ / 12) (a := e₂) (b := e₃) (c := e₁) hΔ
      (by linear_combination hsum) (by linear_combination w148024)
      (by linear_combination w833170) (fun x ↦ by rw [w667676]; ring)
  rw [norm_sub_rev e₃ e₂] at K₂
  rw [norm_sub_rev e₂ e₁, norm_sub_rev e₃ e₁] at K₃
  rcases le_total ‖e₁ - e₂‖ ‖e₁ - e₃‖ with h | h <;>
    rcases le_total ‖e₁ - e₂‖ ‖e₂ - e₃‖ with h' | h' <;>
    rcases le_total ‖e₁ - e₃‖ ‖e₂ - e₃‖ with h'' | h''
  all_goals first
    | exact K₁ (by linarith) (by linarith)
    | exact K₂ (by linarith) (by linarith)
    | exact K₃ (by linarith) (by linarith)

end w387988
