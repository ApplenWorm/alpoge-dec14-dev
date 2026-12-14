module

public import P.M82095
public import P.M47649
public import P.M30363
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

namespace w920300

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

namespace w955698

theorem w000948 (t : ℝ) : (3 / 5 + (t : ℂ) * I).re = 3 / 5 := by norm_num

theorem w296515 (t : ℝ) : (3 / 5 + (t : ℂ) * I).im = t := by norm_num

theorem w107719 (t : ℝ) : 3 / 10 * (1 + |t|) ≤ ‖(3 / 5 + (t : ℂ) * I)‖ := by
  have h1 := Complex.abs_re_le_norm (3 / 5 + (t : ℂ) * I)
  have h2 := Complex.abs_im_le_norm (3 / 5 + (t : ℂ) * I)
  rw [w000948, abs_of_pos (by norm_num)] at h1
  rw [w296515] at h2
  linarith

theorem w275192 (t : ℝ) : 3 / 10 * (1 + |t|) ≤ ‖(3 / 5 + (t : ℂ) * I) + 1‖ := by
  have h1 := Complex.abs_re_le_norm (3 / 5 + (t : ℂ) * I + 1)
  have h2 := Complex.abs_im_le_norm (3 / 5 + (t : ℂ) * I + 1)
  rw [Complex.add_re, w000948, Complex.one_re, abs_of_pos (by norm_num)] at h1
  rw [Complex.add_im, w296515, Complex.one_im, add_zero] at h2
  linarith

theorem w115411 (t : ℝ) : Real.log (2 + |t|) ≤ 4 * (1 + |t|) ^ (1 / 2 : ℝ) := by
  have ht := abs_nonneg t
  have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ 2 + |t|) (by norm_num : (0 : ℝ) < 1 / 2)
  have h2 : (2 + |t|) ^ (1 / 2 : ℝ) ≤ (2 * (1 + |t|)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have h3 : (2 * (1 + |t|)) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (1 / 2 : ℝ) * (1 + |t|) ^ (1 / 2 : ℝ) :=
    Real.mul_rpow (by norm_num) (by linarith)
  have h4 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h5 : 0 ≤ (1 + |t|) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have w911673 : (2 + |t|) ^ (1 / 2 : ℝ) / (1 / 2) = 2 * (2 + |t|) ^ (1 / 2 : ℝ) := by ring
  rw [w911673] at h1
  rw [h3] at h2
  linarith [mul_le_mul_of_nonneg_right h4 h5]

theorem v705769 (D : v478720 sh) {C0 : ℝ}
    (w819175 : ∀ (k : D.idx) (δ : ℝ) (s : ℂ), 0 < δ → δ ≤ 1 → 1 / 2 + δ ≤ s.re → s.re ≤ 3 →
      ‖logDeriv (D.fn k) s‖ ≤ C0 * Real.log (2 + |s.im|) / δ)
    (σ : G) {ξ h : ℝ} (hξ : 1 ≤ ξ) (hh : 0 < h) (w550865 : h ≤ ξ) (t : ℝ) :
    ‖D.w327473 σ ξ h (3 / 5 + t * I)‖ ≤
      (5 / 2 + 40 * (∑ τ : G, ∑ k, ‖D.coef τ k‖) * |C0|) * (800 / 9) * ξ ^ (8 / 5 : ℝ) / h *
        (1 + ‖t‖) ^ (-(3 / 2 : ℝ)) := by
  set s : ℂ := 3 / 5 + (t : ℂ) * I with hs
  set A : ℝ := ∑ τ : G, ∑ k, ‖D.coef τ k‖ with hA
  set u : ℝ := 1 + |t| with hu
  have ht := abs_nonneg t
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have w671926 : 0 ≤ A := Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun k _ => norm_nonneg _
  have w218222 : 0 < ξ := by linarith
  have hsq : 1 ≤ u ^ (1 / 2 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
  have w937357 : ‖1 / ((Fintype.card G : ℂ) * (s - 1))‖ ≤ 5 / 2 := by
    have hs1 : 2 / 5 ≤ ‖s - 1‖ := by
      have := Complex.abs_re_le_norm (s - 1)
      rw [Complex.sub_re, hs, w000948, Complex.one_re] at this
      norm_num at this
      linarith
    have hG : (1 : ℝ) ≤ ‖(Fintype.card G : ℂ)‖ := by
      rw [Complex.norm_natCast]
      exact_mod_cast Fintype.card_pos
    rw [norm_div, norm_one, norm_mul, div_le_iff₀ (by positivity)]
    nlinarith
  have w463900 : ∀ k, ‖logDeriv (D.fn k) s‖ ≤ 40 * |C0| * u ^ (1 / 2 : ℝ) := by
    intro k
    have h1 := w819175 k (1 / 10) s (by norm_num) (by norm_num) (by rw [hs, w000948]; norm_num)
      (by rw [hs, w000948]; norm_num)
    rw [hs, w296515] at h1
    have h2 := w115411 t
    have h3 : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith)
    have h4 : C0 * Real.log (2 + |t|) ≤ |C0| * Real.log (2 + |t|) :=
      mul_le_mul_of_nonneg_right (le_abs_self C0) h3
    have h5 : |C0| * Real.log (2 + |t|) ≤ |C0| * (4 * u ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg C0)
    calc ‖logDeriv (D.fn k) s‖ ≤ C0 * Real.log (2 + |t|) / (1 / 10) := h1
      _ = 10 * (C0 * Real.log (2 + |t|)) := by ring
      _ ≤ 10 * (|C0| * (4 * u ^ (1 / 2 : ℝ))) := by linarith
      _ = 40 * |C0| * u ^ (1 / 2 : ℝ) := by ring
  have hsum : ‖∑ k, D.coef σ k * logDeriv (D.fn k) s‖ ≤ A * (40 * |C0| * u ^ (1 / 2 : ℝ)) := by
    have hM : 0 ≤ 40 * |C0| * u ^ (1 / 2 : ℝ) := by positivity
    have hσ : ∑ k, ‖D.coef σ k‖ ≤ A :=
      Finset.single_le_sum (f := fun τ => ∑ k, ‖D.coef τ k‖)
        (fun τ _ => Finset.sum_nonneg fun k _ => norm_nonneg _) (Finset.mem_univ σ)
    calc ‖∑ k, D.coef σ k * logDeriv (D.fn k) s‖ ≤ ∑ k, ‖D.coef σ k * logDeriv (D.fn k) s‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k, ‖D.coef σ k‖ * (40 * |C0| * u ^ (1 / 2 : ℝ)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (w463900 k) (norm_nonneg _)
      _ = (∑ k, ‖D.coef σ k‖) * (40 * |C0| * u ^ (1 / 2 : ℝ)) := by rw [Finset.sum_mul]
      _ ≤ A * (40 * |C0| * u ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hσ hM
  have hB : ‖1 / ((Fintype.card G : ℂ) * (s - 1)) - ∑ k, D.coef σ k * logDeriv (D.fn k) s‖ ≤
      (5 / 2 + 40 * A * |C0|) * u ^ (1 / 2 : ℝ) := by
    have := norm_sub_le (1 / ((Fintype.card G : ℂ) * (s - 1)))
      (∑ k, D.coef σ k * logDeriv (D.fn k) s)
    nlinarith
  have hsre : s.re = 3 / 5 := by rw [hs, w000948]
  have hW : ‖w519685 ξ h s‖ ≤ 800 / 9 * ξ ^ (8 / 5 : ℝ) / (h * u ^ 2) := by
    have h1 := w212926 w218222 hh (s := s) (by rw [hsre]; norm_num)
    rw [hsre] at h1
    have e1 : (3 / 5 : ℝ) + 1 = 8 / 5 := by norm_num
    rw [e1] at h1
    have h2 : (ξ + h) ^ (8 / 5 : ℝ) ≤ (2 * ξ) ^ (8 / 5 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h3 : (2 * ξ) ^ (8 / 5 : ℝ) = (2 : ℝ) ^ (8 / 5 : ℝ) * ξ ^ (8 / 5 : ℝ) :=
      Real.mul_rpow (by norm_num) w218222.le
    have h4 : (2 : ℝ) ^ (8 / 5 : ℝ) ≤ 4 := by
      calc (2 : ℝ) ^ (8 / 5 : ℝ) ≤ 2 ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by rw [Real.rpow_two]; norm_num
    have hP : 0 ≤ ξ ^ (8 / 5 : ℝ) := Real.rpow_nonneg w218222.le _
    have h5 : (ξ + h) ^ (8 / 5 : ℝ) ≤ 4 * ξ ^ (8 / 5 : ℝ) := by
      rw [h3] at h2
      nlinarith [mul_le_mul_of_nonneg_right h4 hP]
    have w911673 : 9 / 100 * u ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
      have a1 := w107719 t
      have a2 := w275192 t
      rw [← hs] at a1 a2
      have a3 : 0 ≤ 3 / 10 * u := by positivity
      nlinarith [mul_le_mul a1 a2 a3 (norm_nonneg _)]
    have hd : 0 < h * u ^ 2 := by positivity
    have hd' : 0 < h * ‖s‖ * ‖s + 1‖ := by nlinarith
    calc ‖w519685 ξ h s‖ ≤ 2 * (ξ + h) ^ (8 / 5 : ℝ) / (h * ‖s‖ * ‖s + 1‖) := h1
      _ ≤ 2 * (4 * ξ ^ (8 / 5 : ℝ)) / (h * (9 / 100 * u ^ 2)) := by
          apply div_le_div₀ (by positivity) (by linarith) (by positivity)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left w911673 hh.le
      _ = 800 / 9 * ξ ^ (8 / 5 : ℝ) / (h * u ^ 2) := by
          field_simp
          ring
  have hK0 : 0 ≤ 5 / 2 + 40 * A * |C0| := by positivity
  have w354342 : u ^ (-(3 / 2 : ℝ)) = u ^ (1 / 2 : ℝ) / u ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_sub hu0]
    norm_num
  have hnt : ‖t‖ = |t| := Real.norm_eq_abs t
  rw [hnt, ← hu, w354342]
  unfold v478720.w327473
  rw [norm_mul]
  calc ‖1 / ((Fintype.card G : ℂ) * (s - 1)) - ∑ k, D.coef σ k * logDeriv (D.fn k) s‖ *
        ‖w519685 ξ h s‖
      ≤ ((5 / 2 + 40 * A * |C0|) * u ^ (1 / 2 : ℝ)) *
          (800 / 9 * ξ ^ (8 / 5 : ℝ) / (h * u ^ 2)) :=
        mul_le_mul hB hW (norm_nonneg _) (by positivity)
    _ = (5 / 2 + 40 * A * |C0|) * (800 / 9) * ξ ^ (8 / 5 : ℝ) / h * (u ^ (1 / 2 : ℝ) / u ^ 2) := by
        field_simp

end w955698

theorem v478720.w201377 (D : v478720 sh) : ∃ C : ℝ, ∀ (σ : G) (ξ h : ℝ), 1 ≤ ξ → 0 < h → h ≤ ξ →
    ‖1 / (2 * Real.pi) * ∫ t : ℝ, D.w327473 σ ξ h (3 / 5 + t * I)‖ ≤
      C * ξ ^ (8 / 5 : ℝ) / h := by
  obtain ⟨C0, -, w819175⟩ := D.w157998
  set K : ℝ := (5 / 2 + 40 * (∑ τ : G, ∑ k, ‖D.coef τ k‖) * |C0|) * (800 / 9) with hK
  have hgi : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) :=
    integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)
  refine ⟨K * (∫ t : ℝ, (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) / (2 * Real.pi),
    fun σ ξ h hξ hh w550865 => ?_⟩
  have w218222 : 0 < ξ := by linarith
  have hint : ‖∫ t : ℝ, D.w327473 σ ξ h (3 / 5 + t * I)‖ ≤
      ∫ t : ℝ, K * ξ ^ (8 / 5 : ℝ) / h * (1 + ‖t‖) ^ (-(3 / 2 : ℝ)) :=
    norm_integral_le_of_norm_le (hgi.const_mul _)
      (Filter.Eventually.of_forall (w955698.v705769 D w819175 σ hξ hh w550865))
  rw [integral_const_mul] at hint
  have hnc : ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  rw [norm_mul, hnc]
  calc 1 / (2 * Real.pi) * ‖∫ t : ℝ, D.w327473 σ ξ h (3 / 5 + t * I)‖
      ≤ 1 / (2 * Real.pi) * (K * ξ ^ (8 / 5 : ℝ) / h *
          ∫ t : ℝ, (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = K * (∫ t : ℝ, (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) / (2 * Real.pi) * ξ ^ (8 / 5 : ℝ) / h := by
        ring

end w920300
