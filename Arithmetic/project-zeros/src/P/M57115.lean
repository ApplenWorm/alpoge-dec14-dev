module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace w920300.w485381

theorem w366461 {u v : ℝ} (w573381 : 0 ≤ v) (h : u ^ 2 ≤ v ^ 2) : u ≤ v := by
  by_contra hc
  push_neg at hc
  nlinarith [mul_pos (sub_pos.2 hc) (by linarith : (0 : ℝ) < u + v)]

theorem w264680 {t v : ℝ} (w573381 : 0 ≤ v) (h : t ≤ v ^ 2) : Real.sqrt t ≤ v := by
  by_cases ht : 0 ≤ t
  · exact w366461 w573381 (by rw [Real.sq_sqrt ht]; exact h)
  · rw [Real.sqrt_eq_zero_of_nonpos (not_le.1 ht).le]; exact w573381

theorem w029662 {t I x S : ℝ} (hI : 0 ≤ I) (hx : 0 ≤ x) (h : t ≤ I * (x ^ 2 * S)) :
    Real.sqrt t ≤ Real.sqrt I * (x * Real.sqrt S) := by
  have e : Real.sqrt I * (x * Real.sqrt S) = Real.sqrt (I * (x ^ 2 * S)) := by
    rw [Real.sqrt_mul hI, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx]
  rw [e]
  exact Real.sqrt_le_sqrt h

theorem w785802 {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_sqrt hx.le
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  linarith

theorem w694085 {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 4 * x := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 := w785802 (by linarith : (0 : ℝ) < x)
  have h2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
  nlinarith [pow_le_pow_left₀ h0 h1 2]

theorem v095923 (d w153377 w327192 : ℝ) (hd : 0 ≤ d) (w084730 : 0 ≤ w153377) (w858106 : 0 ≤ w327192) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ lq w957407 m : ℝ, 0 ≤ lq → lq ≤ Real.log 2 + w153377 * Real.log x →
      0 ≤ w957407 → w957407 ≤ w327192 * Real.log x → 0 ≤ m → m ≤ x * Real.log x ^ 2 + 1 →
      Real.sqrt (d * m * w957407 + 1) + x * Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x ^ 2 ∧
        2 * Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x := by
  have w877104 := mul_nonneg hd w084730
  have w522437 := mul_nonneg hd w858106
  refine ⟨8 * d * (5 + 3 * w153377) + 4 * (5 * d * w327192 + 1) + 1, by nlinarith, ?_⟩
  intro x hx lq w957407 m w881253 hlq w683104 w672429 hm0 hm
  have hx1 : 1 ≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  have w246520 : Real.log x ≤ x := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have w667311 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have w226118 : lq ≤ 1 + w153377 * x := by have := mul_le_mul_of_nonneg_left w246520 w084730; linarith
  have hS1 : x + 3 * lq + 1 ≤ (5 + 3 * w153377) * x := by nlinarith
  have w418287 : 8 * d * (5 + 3 * w153377) ≤ x := by nlinarith
  have w859824 : 4 * (5 * d * w327192 + 1) ≤ x := by nlinarith
  have hS : 4 * (2 * d * (x + 3 * lq + 1)) ≤ x ^ 2 := by
    have h1 : 2 * d * (x + 3 * lq + 1) ≤ 2 * d * ((5 + 3 * w153377) * x) :=
      mul_le_mul_of_nonneg_left hS1 (by linarith)
    have h2 : 8 * d * (5 + 3 * w153377) * x ≤ x * x := mul_le_mul_of_nonneg_right w418287 hx0.le
    nlinarith
  have hsS : 2 * Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x := by
    have : Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x / 2 := w264680 (by linarith) (by nlinarith)
    linarith
  refine ⟨?_, hsS⟩
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
  have w390114 : m ≤ 5 * x ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (w694085 hx1) hx0.le
    nlinarith
  have w412205 : w957407 ≤ w327192 * x := le_trans w672429 (mul_le_mul_of_nonneg_left w246520 w858106)
  have hR : d * m * w957407 + 1 ≤ (x ^ 2 / 2) ^ 2 := by
    have h1 : d * m * w957407 ≤ d * (5 * x ^ 2) * (w327192 * x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left w390114 hd) w412205 w683104 (mul_nonneg hd (by positivity))
    have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ hx1
    have h2 : 4 * (5 * d * w327192 + 1) * x ^ 3 ≤ x * x ^ 3 :=
      mul_le_mul_of_nonneg_right w859824 (pow_nonneg hx0.le 3)
    nlinarith
  have w528665 : Real.sqrt (d * m * w957407 + 1) ≤ x ^ 2 / 2 := w264680 (by positivity) hR
  have hxS : x * Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_left hsS hx0.le
    nlinarith
  linarith

end w920300.w485381

end
