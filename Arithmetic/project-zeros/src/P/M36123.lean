module

public import P.M23067
public import P.M99878
public import P.M81603
public import P.M71103

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w400859

open w357961 w357961.w080701 w903466

variable {L : Type} [w694147 L]

theorem w586212 (hm : v296260 L = 1) (x : w560912 L) : IsProbabilityMeasure x.v008408 := by
  refine ⟨?_⟩
  have h := w560912.w501527 x
  rw [hm, measureReal_def, ENNReal.toReal_eq_one_iff] at h
  exact h

theorem w733195 (hm : v296260 L = 1) {x : w560912 L} {M : ℝ} (h : w032032 x M) :
    ∀ᵐ t ∂x.v008408, |t| ≤ M := by
  obtain ⟨hlo, hhi⟩ := h
  have w673569 : x.v008408 (Set.Iio (-M)) = 0 := by
    have e := w560912.w600026 x (-M)
    rw [hlo, show val (⊤ : L) = v296260 L from rfl, sub_self] at e
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 e
  have w091498 : ∀ a > M, x.v008408 (Set.Ici a) = 0 := by
    intro a ha
    have e := w560912.w212221 x a
    rw [hhi a ha, w694147.val_bot] at e
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 e
  have w509957 : x.v008408 (Set.Ioi M) = 0 := by
    have hU : Set.Ioi M = ⋃ n : ℕ, Set.Ici (M + 1 / ((n : ℝ) + 1)) := by
      ext t
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
      constructor
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hU]
    exact measure_iUnion_null fun n => w091498 _ (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)
  rw [ae_iff]
  refine measure_mono_null (fun t ht => ?_) (measure_union_null w673569 w509957)
  simp only [Set.mem_setOf_eq, not_le] at ht
  rcases lt_abs.1 ht with h' | h'
  · exact Or.inr h'
  · exact Or.inl (show t < -M by linarith)

theorem w428582 (x : w560912 L) : ∫ t, t ∂x.v008408 = x.v463997 := by
  rw [w560912.w858248 x x, ← w560912.w687610 x x,
    integral_map measurable_fst.aemeasurable measurable_id'.aestronglyMeasurable]

theorem w016133 (hm : v296260 L = 1) {x : w560912 L} {M s K : ℝ} (hM : w032032 x M) (hs : 0 < s)
    (hp : ∫ t, Real.exp (s * t) ∂x.v008408 ≤ K) (hn : ∫ t, Real.exp (-s * t) ∂x.v008408 ≤ K) (T : ℝ≥0) :
    dist x (x.v311397 T) ^ 2 ≤ M ^ 2 * (2 * K * Real.exp (-(s * T))) := by
  haveI := w586212 hm x
  have w700477 := w733195 hm hM
  rw [w560912.w387374]
  have hT : (0 : ℝ) ≤ T := T.2
  have w278394 : ∀ r : ℝ, Integrable (fun a : ℝ => Real.exp (r * a)) x.v008408 := fun r =>
    (integrable_const (Real.exp (|r| * M))).mono'
      (by fun_prop : Measurable fun a : ℝ => Real.exp (r * a)).aestronglyMeasurable (by
        filter_upwards [w700477] with a ha
        rw [Real.norm_eq_abs, Real.abs_exp]
        refine Real.exp_le_exp.2 (le_trans (le_abs_self _) ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ha (abs_nonneg r))
  have hL : Integrable (fun a : ℝ => (max (|a| - (T : ℝ)) 0) ^ 2) x.v008408 :=
    (integrable_const (M ^ 2)).mono' (by fun_prop : Measurable fun a : ℝ => (max (|a| - (T : ℝ)) 0) ^ 2).aestronglyMeasurable (by
      filter_upwards [w700477] with a ha
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (le_max_right _ _)
        (max_le (by linarith [abs_nonneg a]) (le_trans (abs_nonneg a) ha)) 2)
  have w036682 : ∀ᵐ a ∂x.v008408, (max (|a| - (T : ℝ)) 0) ^ 2 ≤
      M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) := by
    filter_upwards [w700477] with a ha
    rcases le_or_gt (|a|) (T : ℝ) with h | h
    · rw [max_eq_right (by linarith)]
      have : 0 ≤ M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) := by positivity
      simpa using this
    · rw [max_eq_left (by linarith)]
      have h0 : 0 ≤ |a| - (T : ℝ) := by linarith
      have h1 : (|a| - (T : ℝ)) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
      have he : Real.exp (s * |a|) ≤ Real.exp (s * a) + Real.exp (-s * a) := by
        rcases le_total 0 a with h' | h'
        · rw [abs_of_nonneg h']
          linarith [Real.exp_pos (-s * a)]
        · rw [abs_of_nonpos h', show s * -a = -s * a by ring]
          linarith [Real.exp_pos (s * a)]
      have h2 : 1 ≤ Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) := by
        calc (1 : ℝ) ≤ Real.exp (-(s * T)) * Real.exp (s * |a|) := by
              rw [← Real.exp_add]
              exact Real.one_le_exp (by nlinarith)
          _ ≤ _ := mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg M)
      rw [mul_one] at h3
      linarith [h1, h3, show M ^ 2 * (Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a))) =
        M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) by ring]
  calc ∫ a, (max (|a| - (T : ℝ)) 0) ^ 2 ∂x.v008408
        ≤ ∫ a, M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) ∂x.v008408 :=
          integral_mono_ae hL (((w278394 s).add (w278394 (-s))).const_mul _) w036682
    _ = M ^ 2 * Real.exp (-(s * T)) * (∫ a, Real.exp (s * a) ∂x.v008408 + ∫ a, Real.exp (-s * a) ∂x.v008408) := by
          rw [integral_const_mul, integral_add (w278394 s) (w278394 (-s))]
    _ ≤ M ^ 2 * Real.exp (-(s * T)) * (K + K) :=
          mul_le_mul_of_nonneg_left (add_le_add hp hn) (by positivity)
    _ = M ^ 2 * (2 * K * Real.exp (-(s * T))) := by ring

end w920300.w400859
