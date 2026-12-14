module

public import P.M81685

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w859841

theorem w370292 {μ : Measure ℝ} [IsFiniteMeasure μ] (int : Integrable (fun a : ℝ => a ^ 2) μ) :
    IntegrableOn (fun t => t * μ.real {a | t ≤ |a|}) (Ioi 0) := by
  have anti : Antitone fun t => μ.real {a : ℝ | t ≤ |a|} := fun s t h => measureReal_mono fun a ha => h.trans ha
  have w776518 := lintegral_rpow_eq_lintegral_meas_le_mul μ (f := fun a : ℝ => |a|) (ae_of_all _ fun a => abs_nonneg a)
    (by fun_prop) two_pos
  have fin := int.lintegral_lt_top
  simp only [Real.rpow_two, sq_abs] at w776518
  rw [w776518, ENNReal.mul_lt_top_iff] at fin
  refine ⟨(measurable_id.mul anti.measurable).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg (le_of_lt ht) measureReal_nonneg)).2 ?_⟩
  have e : ∫⁻ t in Ioi 0, ENNReal.ofReal (t * μ.real {a | t ≤ |a|}) =
      ∫⁻ t in Ioi 0, μ {a | t ≤ |a|} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) :=
    setLIntegral_congr_fun measurableSet_Ioi fun t ht => by
      rw [ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
      norm_num
  rw [e]
  rcases fin with h | h | h
  · exact h.2
  · simp at h
  · simp [h]

variable {L : Type*} [w694147 L]

theorem w214935 {s : ℝ → L} (anti : Antitone s) (left : ∀ a, s a = ⨅ b ∈ Iio a, s b) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (h : ∀ a, μ.real (Ici a) = val (s a)) (hm : μ.real univ = v296260 L)
    (int : Integrable (fun a : ℝ => a ^ 2) μ) : w023178 s := by
  have w573381 : Antitone fun a => val (s a) := fun a b h => w919496.w472769 (anti h)
  refine ⟨anti, left, w694147.w614521 ?_, w694147.w974805 ?_, ?_, ?_⟩
  · have lim := (ENNReal.tendsto_toReal (measure_ne_top μ univ)).comp (tendsto_measure_Ici_atBot μ)
    exact hm ▸ le_of_tendsto' lim fun a => (h a).trans_le (w919496.w472769 (le_iSup s a))
  · have lim := tendsto_measure_iInter_atTop (μ := μ) (s := fun a : ℝ => Ici a)
      (fun a => measurableSet_Ici.nullMeasurableSet) (fun a b hab => Ici_subset_Ici.2 hab) ⟨0, measure_ne_top _ _⟩
    rw [show ⋂ a : ℝ, Ici a = ∅ from eq_empty_of_forall_notMem fun b hb =>
      (lt_add_one b).not_ge (mem_iInter.1 hb (b + 1)), measure_empty] at lim
    exact ge_of_tendsto' ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim)
      fun a => (w919496.w472769 (iInf_le s a)).trans (h a).ge
  · refine (w370292 int).mono' (measurable_id.mul w573381.measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt ha) (w694147.w919790 _)), ← h]
    exact mul_le_mul_of_nonneg_left (measureReal_mono fun b hb => le_trans hb (le_abs_self b)) (le_of_lt ha)
  · have neg : IntegrableOn (fun t => -t * μ.real {a | -t ≤ |a|}) (Iio 0) :=
      IntegrableOn.comp_neg_Iio (f := fun t => t * μ.real {a | t ≤ |a|}) 
        (by rw [neg_zero]; exact w370292 int)
    refine neg.mono' (measurable_id.mul (measurable_const.sub w573381.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Real.norm_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) (sub_nonneg.2 (w694147.w021539 _))),
      ← h, ← hm, ← measureReal_compl measurableSet_Ici, ← neg_mul]
    refine mul_le_mul_of_nonneg_left (measureReal_mono fun b hb => ?_) (neg_nonneg.2 (le_of_lt ha))
    exact (neg_le_neg (not_le.1 hb).le).trans (neg_le_abs b)

theorem w235693 {α : Type*} [CompleteLattice α] {s : ℝ → α} (anti : Antitone s) (a : ℝ) :
    ⨅ b ∈ Iio a, s b = ⨅ n : ℕ, s (a - 1 / (n + 1)) := by
  refine le_antisymm (le_iInf fun n => biInf_le s (mem_Iio.2 (sub_lt_self a Nat.one_div_pos_of_nat)))
    (le_iInf₂ fun b hb => ?_)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_Iio.1 hb))
  exact (iInf_le _ n).trans (anti (by linarith))

theorem w690707 {α : Type*} [CompleteLattice α] (s : ℝ → α) (a : ℝ) :
    ⨅ b ∈ Iio a, s b = ⨅ b ∈ Iio a, ⨅ c ∈ Iio b, s c := by
  refine le_antisymm (le_iInf₂ fun b hb => biInf_mono fun c hc => lt_trans hc hb) (le_iInf₂ fun c hc => ?_)
  obtain ⟨b, h₁, h₂⟩ := exists_between (mem_Iio.1 hc)
  exact (iInf₂_le b h₂).trans (iInf₂_le c h₁)

end w357961.w859841
