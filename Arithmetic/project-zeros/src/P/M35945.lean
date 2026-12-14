module

public import P.M04716
public import P.M74451
public import P.M67453
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace w920300

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem w668633 : ∃ C : ℝ, ∀ (T δ : ℝ) (F : G → ℝ → ℝ), 0 < T → 0 < δ → δ ≤ 1 / 4 →
    w553128 T F →
      -(C * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) ≤
        ∫ t : ℝ, ((1 / 2 + δ + t * I - 1)⁻¹).re *
          ‖∑ τ : G, w857576 T (F τ) t‖ ^ 2 / Fintype.card G := by
  refine ⟨8 * Real.pi, fun T δ F hT hδ w472162 hF => ?_⟩
  have hz : ∀ τ u, u ∉ Set.Icc 0 T → F τ u = 0 := fun τ => (hF τ).2.2
  have w700477 : ∀ τ, ∃ M, ∀ u, |F τ u| ≤ M := fun τ =>
    w104525.w808039 hT.le (hF τ).2.1 (hz τ)
  choose M hM using w700477
  have w966920 : ∀ τ, Integrable (F τ) ∧ Integrable fun u => F τ u ^ 2 := fun τ =>
    w104525.w677057 (hF τ).1 (hM τ) (hz τ)
  have w844297 : Measurable fun u => ∑ τ : G, F τ u :=
    Finset.measurable_sum Finset.univ fun τ _ => (hF τ).1
  have w240610 : ∀ u, |∑ τ : G, F τ u| ≤ ∑ τ : G, M τ := fun u =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ => hM τ u)
  have w827268 : ∀ u, u ∉ Set.Icc 0 T → ∑ τ : G, F τ u = 0 := fun u hu =>
    Finset.sum_eq_zero fun τ _ => hz τ u hu
  obtain ⟨hhi, w578035⟩ := w104525.w677057 w844297 w240610 w827268
  have hPl := w249945.w227052 w844297 hhi w578035
  have hS : ∀ t : ℝ, ∑ τ : G, w857576 T (F τ) t =
      ∫ u : ℝ, ((∑ τ : G, F τ u : ℝ) : ℂ) * cexp (t * u * I) := by
    intro t
    have w313712 : ∀ τ, w857576 T (F τ) t = ∫ u : ℝ, (F τ u : ℂ) * cexp (t * u * I) := by
      intro τ
      exact w104525.w759399 hT.le fun u hu => by simp [hz τ u hu]
    have hint : ∀ τ ∈ (Finset.univ : Finset G),
        Integrable fun u : ℝ => (F τ u : ℂ) * cexp (t * u * I) := by
      intro τ _
      have w118301 := (hF τ).1
      have hmeas : Measurable fun u : ℝ => (F τ u : ℂ) * cexp (t * u * I) := by fun_prop
      refine ((w966920 τ).1.norm).mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
      have e : (t : ℂ) * u * I = ((t * u : ℝ) : ℂ) * I := by push_cast; ring
      simp only [norm_mul, e, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, le_refl]
    simp_rw [w313712]
    rw [← integral_finset_sum _ hint]
    congr 1; funext u
    push_cast
    rw [Finset.sum_mul]
  have hP0 : 0 ≤ ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2 := Finset.sum_nonneg fun τ _ =>
    intervalIntegral.integral_nonneg hT.le fun u _ => sq_nonneg _
  have hK : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hCS : ∫ u, (∑ τ : G, F τ u) ^ 2 ≤
      Fintype.card G * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2 := by
    have hsq : ∀ τ, ∫ u in (0 : ℝ)..T, F τ u ^ 2 = ∫ u, F τ u ^ 2 := fun τ =>
      w104525.w759399 hT.le fun u hu => by simp [hz τ u hu]
    simp_rw [hsq]
    rw [← integral_finset_sum _ fun τ _ => (w966920 τ).2, ← integral_const_mul]
    refine integral_mono w578035
      ((integrable_finset_sum _ fun τ _ => (w966920 τ).2).const_mul _) fun u => ?_
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset G)) (f := fun τ => F τ u)
    simpa [Finset.card_univ] using this
  set f : ℝ → ℝ := fun t => ((1 / 2 + δ + t * I - 1)⁻¹).re *
      ‖∑ τ : G, w857576 T (F τ) t‖ ^ 2 / Fintype.card G with hf
  by_cases hfi : Integrable f
  · have hneg : ∫ t, -f t ≤ 8 * Real.pi * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2 := by
      have w167635 : ∀ t, ENNReal.ofReal (-f t) ≤ ENNReal.ofReal (4 / Fintype.card G) *
          ENNReal.ofReal (‖∫ u : ℝ, ((∑ τ : G, F τ u : ℝ) : ℂ) * cexp (t * u * I)‖ ^ 2) := by
        intro t
        rw [← ENNReal.ofReal_mul (by positivity), ← hS t]
        apply ENNReal.ofReal_le_ofReal
        obtain ⟨_, h4⟩ := w104525.w202127 hδ w472162 t
        simp only [hf]
        have hX : 0 ≤ ‖∑ τ : G, w857576 T (F τ) t‖ ^ 2 := by positivity
        have e1 : -(((1 / 2 + δ + t * I - 1)⁻¹).re * ‖∑ τ : G, w857576 T (F τ) t‖ ^ 2 /
            Fintype.card G) = -((1 / 2 + δ + t * I - 1)⁻¹).re * ‖∑ τ : G, w857576 T (F τ) t‖ ^ 2 /
            Fintype.card G := by ring
        have e2 : 4 / (Fintype.card G : ℝ) * ‖∑ τ : G, w857576 T (F τ) t‖ ^ 2 =
            4 * ‖∑ τ : G, w857576 T (F τ) t‖ ^ 2 / Fintype.card G := by ring
        rw [e1, e2]
        gcongr
        linarith
      have hl : ENNReal.ofReal (∫ t, -f t) ≤
          ENNReal.ofReal (8 * Real.pi * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal (f := fun t => -f t) hfi.neg (Filter.Eventually.of_forall fun t => by
          obtain ⟨h0, _⟩ := w104525.w202127 hδ w472162 t
          simp only [hf, Pi.zero_apply]
          have : ((1 / 2 + δ + t * I - 1)⁻¹).re * ‖∑ τ : G, w857576 T (F τ) t‖ ^ 2 /
              Fintype.card G ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h0 (by positivity))
              hK.le
          linarith)]
        calc ∫⁻ t, ENNReal.ofReal (-f t)
            ≤ ∫⁻ t : ℝ, ENNReal.ofReal (4 / Fintype.card G) * ENNReal.ofReal
                (‖∫ u : ℝ, ((∑ τ : G, F τ u : ℝ) : ℂ) * cexp (t * u * I)‖ ^ 2) :=
              lintegral_mono w167635
          _ = ENNReal.ofReal (4 / Fintype.card G) * ∫⁻ t : ℝ, ENNReal.ofReal
                (‖∫ u : ℝ, ((∑ τ : G, F τ u : ℝ) : ℂ) * cexp (t * u * I)‖ ^ 2) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (4 / Fintype.card G) *
                ENNReal.ofReal (2 * Real.pi * ∫ u, (∑ τ : G, F τ u) ^ 2) := mul_le_mul' le_rfl hPl
          _ = ENNReal.ofReal (4 / Fintype.card G * (2 * Real.pi * ∫ u, (∑ τ : G, F τ u) ^ 2)) :=
              (ENNReal.ofReal_mul (by positivity)).symm
          _ ≤ _ := by
              apply ENNReal.ofReal_le_ofReal
              calc 4 / (Fintype.card G : ℝ) * (2 * Real.pi * ∫ u, (∑ τ : G, F τ u) ^ 2)
                  ≤ 4 / (Fintype.card G : ℝ) * (2 * Real.pi *
                      (Fintype.card G * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2)) := by
                    gcongr
                _ = _ := by field_simp; ring
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hl
    rw [integral_neg] at hneg
    linarith
  · rw [integral_undef hfi]
    have : 0 ≤ 8 * Real.pi * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2 := by positivity
    linarith

end w920300
