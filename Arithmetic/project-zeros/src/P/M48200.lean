module

public import P.M23841
public import P.M78726
public import P.M24894
public import P.M70446

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section w771790

variable {N k M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ}

theorem w707146 (P : w189047) (h η : ℝ) (j : ℕ) : Measurable (w189047.w321324 P h η j) := by
  unfold w189047.w321324
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  have hg : Measurable fun μ : ℝ => Real.log (μ / h) / η :=
    (Real.measurable_log.comp (measurable_id.div_const h)).div_const η
  exact (measurable_from_top (f := fun z : ℤ => P j (z - 1))).comp (Int.measurable_ceil.comp hg)

theorem w315677 {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (D : ℕ) (Θ : ℝ) (α j : ℕ) :
    Measurable (slice D Θ (w599257 (n := k) f h η r h β i) α j) := by
  have hc : Measurable (w183593 (n := k) f h η β.1 j) := by
    have : w183593 (n := k) f h η β.1 j = fun μ => ∑ k' : Fin k, w189047.w321324 (w189047.w225257 fun k'' => f β.1 k'' - k') h η j μ := by
      funext μ
      simp [w183593, Finset.sum_apply]
    rw [this]
    exact Finset.measurable_sum _ fun k' _ => w707146 _ _ _ _
  have hb : Measurable (w826752 f h η β j) := w707146 _ _ _ _
  have w639332 : Measurable fun μ : ℝ => ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * w047857.w687699 r i).toNNReal := by
    fun_prop
  have w908846 : Measurable (w599257 (n := k) f h η r h β i j) := by
    show Measurable fun μ => w183593 (n := k) f h η β.1 j μ +
      ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * w047857.w687699 r i).toNNReal * w826752 f h η β j μ
    exact hc.add (w639332.mul hb)
  unfold slice
  exact measurable_const.min (measurable_real_toNNReal.comp
    (((measurable_const.mul (measurable_coe_nnreal_real.comp w908846)).div_const Θ).sub_const _))

theorem w885682 (D : ℕ) (Θ : ℝ) (a : ℕ → ℝ → ℝ≥0) (α j : ℕ) (μ : ℝ) : (slice D Θ a α j μ : ℝ) ≤ 1 := by
  unfold slice
  exact_mod_cast min_le_left _ _

theorem w146222 (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    (w189047.w321324 (w189047.w225257 g) h η j μ : ℝ) ≤ 1 := by
  unfold w189047.w321324 w189047.w225257
  split_ifs <;> simp

theorem w583618 (p : ℕ) [Fact p.Prime] (hh : 0 < h) (hβ : 0 ≤ β₀) :
    (w099946 p).real (Set.Ioc h (h * Real.exp β₀)) ≤ β₀ := by
  have hsub : Set.Ioc h (h * Real.exp β₀) ⊆ Real.log ⁻¹' Set.Ioc (Real.log h) (Real.log h + β₀) := by
    intro μ hμ
    have hμ0 : 0 < μ := hh.trans hμ.1
    refine ⟨Real.log_lt_log hh hμ.1, ?_⟩
    calc Real.log μ ≤ Real.log (h * Real.exp β₀) := Real.log_le_log hμ0 hμ.2
      _ = Real.log h + β₀ := by rw [Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp]
  have w428092 : w099946 p (Real.log ⁻¹' Set.Ioc (Real.log h) (Real.log h + β₀)) ≤ ENNReal.ofReal β₀ := by
    rw [← Measure.map_apply Real.measurable_log measurableSet_Ioc, w357961.w080701.w910652.w134305 (p := p)]
    calc (volume.restrict (Set.Ico 0 (0 + Real.log p))) (Set.Ioc (Real.log h) (Real.log h + β₀))
        ≤ volume (Set.Ioc (Real.log h) (Real.log h + β₀)) := Measure.restrict_apply_le _ _
      _ = ENNReal.ofReal β₀ := by rw [Real.volume_Ioc]; ring_nf
  have h1 : w099946 p (Set.Ioc h (h * Real.exp β₀)) ≤ ENNReal.ofReal β₀ := (measure_mono hsub).trans w428092
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal hβ h1

theorem w625057 (p : ℕ) [Fact p.Prime] (hh : 0 < h) (hβ₀ : β₀ ≤ 1 / 100) :
    (w099946 p).real (Set.Ioc h (h * Real.exp β₀)) ≤ 1 / 100 := by
  rcases le_or_gt 0 β₀ with hβ | hβ
  · exact (w583618 p hh hβ).trans hβ₀
  · have hW : Set.Ioc h (h * Real.exp β₀) = ∅ := by
      refine Set.Ioc_eq_empty fun hlt => ?_
      have : Real.exp β₀ < 1 := (Real.exp_lt_exp.2 hβ).trans_eq Real.exp_zero
      nlinarith
    rw [hW]
    simp

theorem w488640 (w054873 : ∀ t, w699599 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (w282593 : η ≤ 1 / D) (p n : ℕ) [Fact p.Prime] (w999132 : k ≤ n) :
    ∑ α ∈ Finset.range D, w883580.Cone.w521941 p n (slice D (64 * k) (w599257 (n := k) f h η r h β i) α)
        (w189047.w321324 (w189047.w225257 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n)) h η) ≤
      4 * k ∧
    ∀ α, w699599 β₀ η k (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n) := by
  refine ⟨?_, fun α => w805593.w835062 f w054873 hβ₀ hh hη hr hk β i hD w282593 n w999132 α⟩
  classical
  have w743437 : MeasurableSet (w357961.w560388.v383305 p) := by unfold w357961.w560388.v383305; exact measurableSet_Ioo
  let F : ℕ → ℕ → ℝ → ℝ := fun α j μ =>
    ((w883580.v036057 p ((slice D (64 * k) (w599257 (n := k) f h η r h β i) α) j) μ : ℝ) -
      (w883580.v036057 p (w189047.w321324 (w189047.w225257 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n)) h η j) μ : ℝ)) ^ 2
  have w469651 : ∀ (g : ℝ → ℝ≥0) (μ : ℝ), (w883580.v036057 p g μ : ℝ) = if μ ∈ w357961.w560388.v383305 p then (g μ : ℝ) else 0 := by
    intro g μ
    by_cases hμ : μ ∈ w357961.w560388.v383305 p <;> simp [w883580.v036057, Set.indicator, hμ]
  have w203289 : ∀ α j μ, 0 ≤ F α j μ ∧ F α j μ ≤ 1 := by
    intro α j μ
    have ha := w885682 D (64 * k) (w599257 (n := k) f h η r h β i) α j μ
    have hb := w146222 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n) h η j μ
    have ha0 : (0 : ℝ) ≤ ((slice D (64 * k) (w599257 (n := k) f h η r h β i) α) j μ : ℝ) := NNReal.coe_nonneg _
    have w055743 : (0 : ℝ) ≤ (w189047.w321324 (w189047.w225257 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) := NNReal.coe_nonneg _
    refine ⟨sq_nonneg _, ?_⟩
    simp only [F, w469651]
    split_ifs <;> nlinarith
  have w882459 : ∀ α j, Measurable (F α j) := by
    intro α j
    have h1 := ((w315677 (h := h) (η := η) f β i D (64 * k) α j).indicator w743437)
    have h2 := ((w707146 (w189047.w225257 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n)) h η j).indicator w743437)
    exact ((measurable_coe_nnreal_real.comp h1).sub (measurable_coe_nnreal_real.comp h2)).pow_const 2
  have w369606 : ∀ α j, Integrable (F α j) (w099946 p) := fun α j =>
    Integrable.mono' (integrable_const (1 : ℝ)) (w882459 α j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (w203289 α j μ).1]; exact (w203289 α j μ).2)
  have w167635 : ∀ j, j < n → ∀ μ, ∑ α ∈ Finset.range D, F α j μ ≤
      2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
    intro j hj μ
    refine le_trans (Finset.sum_le_sum fun α _ => ?_) (w805593.w566405 f w054873 hβ₀ hh hη hr hk β i hD w282593 n w999132 hj μ)
    simp only [F, w469651]
    split_ifs
    · exact le_rfl
    · simp only [sub_zero, zero_pow two_ne_zero]; exact sq_nonneg _
  have hW := w625057 (h := h) (β₀ := β₀) p hh hβ₀
  have w837253 : ∀ j, j < n → ∫ μ, (∑ α ∈ Finset.range D, F α j μ) ∂w099946 p ≤
      (if j < k then 1 else 0) * (2 / 100) := by
    intro j hj
    have hg : (fun μ => 2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then (1 : ℝ) else 0)) =
        if j < k then (Set.Ioc h (h * Real.exp β₀)).indicator (fun _ => (2 : ℝ)) else 0 := by
      funext μ
      by_cases hjk : j < k <;> by_cases hμ : μ ∈ Set.Ioc h (h * Real.exp β₀) <;> simp [hjk, hμ, Set.indicator]
    have w248352 : Integrable (fun μ => 2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then (1 : ℝ) else 0))
        (w099946 p) := by
      rw [hg]
      split_ifs
      · exact (integrable_const (2 : ℝ)).indicator measurableSet_Ioc
      · exact integrable_zero _ _ _
    refine (integral_mono (integrable_finset_sum _ fun α _ => w369606 α j) w248352 (w167635 j hj)).trans ?_
    rw [hg]
    split_ifs
    · rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]
      nlinarith
    · simp
  calc ∑ α ∈ Finset.range D, w883580.Cone.w521941 p n (slice D (64 * k) (w599257 (n := k) f h η r h β i) α)
          (w189047.w321324 (w189047.w225257 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n)) h η)
        = ∑ j ∈ Finset.range n, ∫ μ, (∑ α ∈ Finset.range D, F α j μ) ∂w099946 p := by
          simp only [w883580.Cone.w521941]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finset_sum _ fun α _ => w369606 α j]
          rfl
      _ ≤ ∑ j ∈ Finset.range n, (if j < k then 1 else 0) * (2 / 100 : ℝ) :=
          Finset.sum_le_sum fun j hj => w837253 j (Finset.mem_range.1 hj)
      _ = ((Finset.range n).filter (· < k)).card * (2 / 100 : ℝ) := by
          rw [← Finset.sum_mul, Finset.sum_boole]
      _ ≤ k * (2 / 100 : ℝ) := by
          gcongr
          exact (Finset.card_le_card (t := Finset.range k) fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact hj.2).trans (Finset.card_range k).le
      _ ≤ 4 * k := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith

theorem w632046 (hh : 0 < h) (t : ℝ) : (h * Real.exp β₀ - h) * (t * 2 / h) = t * (2 * (Real.exp β₀ - 1)) := by
  field_simp

theorem w798117 (w054873 : ∀ t, w699599 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (w282593 : η ≤ 1 / D) (n : ℕ) (w999132 : k ≤ n) :
    ∑ α ∈ Finset.range D, w184041 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h β₀ n ≤
      ∑ α ∈ Finset.range D,
        w189047.wt (w189047.w225257 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n)) η n 0
          (w519940 β₀ η) + 4 * k := by
  classical
  have w169137 : ∀ α, 0 ≤ w189047.wt (w189047.w225257 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n)) η n 0 (w519940 β₀ η) := by
    intro α
    unfold w189047.wt
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k' _ => mul_nonneg (NNReal.coe_nonneg _) ?_
    have : Real.exp (k' * η) ≤ Real.exp ((k' + 1) * η) := Real.exp_le_exp.2 (by nlinarith)
    linarith
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  rcases le_or_gt β₀ 0 with hβ | hβ
  · have hW : Set.Ioc h (h * Real.exp β₀) = ∅ := by
      refine Set.Ioc_eq_empty fun hlt => ?_
      have : Real.exp β₀ ≤ 1 := (Real.exp_le_exp.2 hβ).trans_eq Real.exp_zero
      nlinarith
    have h0 : ∀ α, w184041 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h β₀ n = 0 := fun α => by simp [w184041, hW]
    simp only [h0, Finset.sum_const_zero]
    have := Finset.sum_nonneg fun α (_ : α ∈ Finset.range D) => w169137 α
    linarith
  have hst : ∀ α, w184041 (w189047.w321324 (w189047.w225257 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n)) h η) h β₀ n =
      w189047.wt (w189047.w225257 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n)) η n 0 (w519940 β₀ η) := fun α =>
    w045057 _ hh hη hβ n fun j k' w713276 => by
      refine (w805593.w835062 f w054873 hβ₀ hh hη hr hk β i hD w282593 n w999132 α).2 k' fun h0 => w713276 ?_
      simp [w189047.w225257, h0]
  simp only [← hst]
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have w700477 : ∀ g : ℝ → ℝ≥0, Measurable g → (∀ μ, (g μ : ℝ) ≤ 1) →
      Integrable (fun μ => (g μ : ℝ) / h) (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := by
    intro g hg hg1
    refine Integrable.mono' (integrable_const (1 / h)) ((measurable_coe_nnreal_real.comp hg).div_const h).aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (NNReal.coe_nonneg _) hh.le)]
    exact div_le_div_of_nonneg_right (hg1 μ) hh.le
  have hia : ∀ α j, Integrable (fun μ => ((slice D (64 * k) (w599257 (n := k) f h η r h β i) α) j μ : ℝ) / h) (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := fun α j =>
    w700477 _ (w315677 (h := h) (η := η) f β i D (64 * k) α j) (w885682 _ _ _ α j)
  have hib : ∀ α j, Integrable (fun μ => (w189047.w321324 (w189047.w225257 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)
      (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := fun α j =>
    w700477 _ (w707146 _ h η j) (w146222 _ h η j)
  have hvol : volume.real (Set.Ioc h (h * Real.exp β₀)) = h * Real.exp β₀ - h :=
    Real.volume_real_Ioc_of_le (le_mul_of_one_le_right hh.le (Real.one_le_exp hβ.le))
  have w246939 : ∀ j, j < n → ∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, ((slice D (64 * k) (w599257 (n := k) f h η r h β i) α) j μ : ℝ) / h) ≤
      (∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, (w189047.w321324 (w189047.w225257 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)) +
        (if j < k then 1 else 0) * (2 * (Real.exp β₀ - 1)) := by
    intro j hjn
    have hc : Integrable (fun _ : ℝ => (if j < k then (1 : ℝ) else 0) * 2 / h) (volume.restrict (Set.Ioc h (h * Real.exp β₀))) :=
      integrable_const _
    calc ∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, ((slice D (64 * k) (w599257 (n := k) f h η r h β i) α) j μ : ℝ) / h)
        ≤ ∫ μ in Set.Ioc h (h * Real.exp β₀), ((∑ α ∈ Finset.range D,
            (w189047.w321324 (w189047.w225257 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h) + (if j < k then (1 : ℝ) else 0) * 2 / h) := by
          refine integral_mono (integrable_finset_sum _ fun α _ => hia α j)
            ((integrable_finset_sum _ fun α _ => hib α j).add hc) fun μ => ?_
          have w167635 := w805593.v812981 f w054873 hβ₀ hh hη hr hk β i hD w282593 n w999132 hjn μ
          have hind : 2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then (1 : ℝ) else 0) ≤ (if j < k then (1 : ℝ) else 0) * 2 := by
            by_cases h1 : j < k
            · by_cases h2 : μ ∈ Set.Ioc h (h * Real.exp β₀) <;> simp [h1, h2]
            · simp [h1]
          simp only [← Finset.sum_div]
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by linarith) hh.le
      _ = (∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D,
            (w189047.w321324 (w189047.w225257 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)) +
            (if j < k then 1 else 0) * (2 * (Real.exp β₀ - 1)) := by
          rw [integral_add (integrable_finset_sum _ fun α _ => hib α j) hc, setIntegral_const, hvol, smul_eq_mul]
          rw [w632046 hh]
  have w166399 : Real.exp β₀ ≤ 3 := by
    have := Real.exp_one_lt_d9
    have h1 : Real.exp β₀ ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
    linarith
  have he1 : 1 ≤ Real.exp β₀ := Real.one_le_exp hβ.le
  calc ∑ α ∈ Finset.range D, w184041 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h β₀ n
      = ∑ j ∈ Finset.range n, ∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, ((slice D (64 * k) (w599257 (n := k) f h η r h β i) α) j μ : ℝ) / h) := by
        simp only [w184041]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finset_sum _ fun α _ => hia α j]
    _ ≤ ∑ j ∈ Finset.range n, ((∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D,
          (w189047.w321324 (w189047.w225257 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)) +
          (if j < k then 1 else 0) * (2 * (Real.exp β₀ - 1))) :=
        Finset.sum_le_sum fun j hj => w246939 j (Finset.mem_range.1 hj)
    _ = ∑ α ∈ Finset.range D, w184041 (w189047.w321324 (w189047.w225257 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n)) h η) h β₀ n +
          ((Finset.range n).filter (· < k)).card * (2 * (Real.exp β₀ - 1)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole]
        congr 1
        simp only [w184041]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finset_sum _ fun α _ => hib α j]
    _ ≤ ∑ α ∈ Finset.range D, w184041 (w189047.w321324 (w189047.w225257 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h β i) α) h η n)) h η) h β₀ n + 4 * k := by
        have hcard : (((Finset.range n).filter (· < k)).card : ℝ) ≤ k := by
          exact_mod_cast (Finset.card_le_card (t := Finset.range k) fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact hj.2).trans (Finset.card_range k).le
        have hc0 : (0 : ℝ) ≤ 2 * (Real.exp β₀ - 1) := by linarith
        have : (((Finset.range n).filter (· < k)).card : ℝ) * (2 * (Real.exp β₀ - 1)) ≤ k * 4 :=
          mul_le_mul hcard (by linarith) hc0 w532320
        linarith

end w771790

end w920300.v493898
