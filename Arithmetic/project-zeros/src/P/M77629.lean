module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace w920300.w717963

theorem w595661 (d w153377 w327192 w988597 : ℝ) (hd : 1 ≤ d) (w084730 : 1 ≤ w153377) (w858106 : 1 ≤ w327192) (w194647 : 0 ≤ w988597) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ lq w957407 m w082622 : ℝ, 0 ≤ lq → lq ≤ Real.log 2 + w153377 * Real.log x →
      0 ≤ w957407 → w957407 ≤ w327192 * Real.log x → 0 ≤ m → m ≤ x * Real.log x ^ 2 + 1 → 0 ≤ w082622 → w082622 ≤ w988597 →
      m * (2 * lq * (1 + 2 * lq)) * (Real.sqrt (d * m * w957407 + 1) + x * Real.sqrt (2 * d * (x + 3 * lq + 1))) +
          w082622 * (2 * x ^ 2) * (x * Real.sqrt (2 * d * (x + 3 * lq + 1))) ≤ x ^ 5 := by
  have w579870 : 0 ≤ d := by linarith
  have w195586 : 0 ≤ w153377 := by linarith
  have w401664 : 0 ≤ w327192 := by linarith
  set C : ℝ := 210 * w153377 ^ 2 * (11 * d * w327192 + 22 * d * w153377) + 44 * d * w153377 * w988597 with w517777
  have w819175 : 0 ≤ C := by positivity
  refine ⟨max 16 (C ^ 2 + 1), le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro x hx lq w957407 m w082622 w881253 hlq w683104 w672429 hm0 hm w950516 w497336
  have w874153 : 16 ≤ x := le_trans (le_max_left _ _) hx
  have hxC : C ^ 2 + 1 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨y, hy0, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = y ^ 2 :=
    ⟨Real.sqrt x, Real.sqrt_nonneg _, (Real.sq_sqrt (by linarith)).symm⟩
  have w159705 : 4 ≤ y := by nlinarith
  have w567796 : C ≤ y := by nlinarith
  have w463900 : Real.log (y ^ 2) ≤ 2 * y := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < y)
    push_cast
    linarith
  have w823810 : 0 ≤ Real.log (y ^ 2) := Real.log_nonneg (by nlinarith)
  have w141982 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have w587197 : 1 ≤ w153377 * y := by nlinarith
  have hq : lq ≤ 3 * w153377 * y := by nlinarith
  have w512847 : w957407 ≤ 2 * w327192 * y := by nlinarith
  have w508645 : m ≤ 5 * y ^ 4 := by
    have h1 : Real.log (y ^ 2) ^ 2 ≤ 4 * y ^ 2 := by nlinarith
    have h2 : y ^ 2 * Real.log (y ^ 2) ^ 2 ≤ y ^ 2 * (4 * y ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  have hs1 : Real.sqrt (d * m * w957407 + 1) ≤ 11 * d * w327192 * y ^ 3 := by
    have hA : d * m * w957407 ≤ d * (5 * y ^ 4) * (2 * w327192 * y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left w508645 w579870) w512847 w683104 (by positivity)
    have w821561 : 1 ≤ d * w327192 := one_le_mul_of_one_le_of_one_le hd w858106
    have w221368 : 1 ≤ y ^ 5 := one_le_pow₀ (by linarith)
    have hP : 1 ≤ d * w327192 * y ^ 5 := one_le_mul_of_one_le_of_one_le w821561 w221368
    have hQ : 1 ≤ 11 * d * w327192 * y := by
      have := one_le_mul_of_one_le_of_one_le w821561 (by linarith : (1 : ℝ) ≤ y)
      linarith
    have hR : 11 * (d * w327192 * y ^ 5) ≤ 11 * (d * w327192 * y ^ 5) * (11 * d * w327192 * y) :=
      le_mul_of_one_le_right (by positivity) hQ
    have hB : d * m * w957407 + 1 ≤ (11 * d * w327192 * y ^ 3) ^ 2 := by linarith
    calc Real.sqrt (d * m * w957407 + 1) ≤ Real.sqrt ((11 * d * w327192 * y ^ 3) ^ 2) := Real.sqrt_le_sqrt hB
      _ = 11 * d * w327192 * y ^ 3 := Real.sqrt_sq (by positivity)
  have w344415 : y ^ 2 * Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ 22 * d * w153377 * y ^ 3 := by
    have w574872 : 1 ≤ y ^ 2 := by linarith
    have w315725 : y * 1 ≤ y * y := mul_le_mul_of_nonneg_left (by linarith) hy0
    have e1 : 1 * y ^ 2 ≤ w153377 * y ^ 2 := mul_le_mul_of_nonneg_right w084730 (by positivity)
    have e2 : w153377 * y ≤ w153377 * (y * y) := mul_le_mul_of_nonneg_left (by linarith) w195586
    have hI : y ^ 2 + 3 * lq + 1 ≤ 11 * w153377 * y ^ 2 := by linarith
    have h2 : 2 * d * (y ^ 2 + 3 * lq + 1) ≤ 2 * d * (11 * w153377 * y ^ 2) :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    have w709351 : 1 ≤ 22 * d * w153377 := by
      have := one_le_mul_of_one_le_of_one_le hd w084730
      linarith
    have h3 : 22 * d * w153377 * y ^ 2 ≤ 22 * d * w153377 * y ^ 2 * (22 * d * w153377) :=
      le_mul_of_one_le_right (by positivity) w709351
    have hB : 2 * d * (y ^ 2 + 3 * lq + 1) ≤ (22 * d * w153377 * y) ^ 2 := by linarith
    have hS : Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ 22 * d * w153377 * y :=
      calc Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ Real.sqrt ((22 * d * w153377 * y) ^ 2) :=
            Real.sqrt_le_sqrt hB
        _ = 22 * d * w153377 * y := Real.sqrt_sq (by positivity)
    calc y ^ 2 * Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ y ^ 2 * (22 * d * w153377 * y) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = 22 * d * w153377 * y ^ 3 := by ring
  have hS1 := Real.sqrt_nonneg (d * m * w957407 + 1)
  have hS2 := Real.sqrt_nonneg (2 * d * (y ^ 2 + 3 * lq + 1))
  have hB1 : 2 * lq * (1 + 2 * lq) ≤ 2 * (3 * w153377 * y) * (1 + 2 * (3 * w153377 * y)) := by
    have h := mul_le_mul hq hq w881253 (by positivity)
    linarith
  have hT := add_le_add hs1 w344415
  have h1 : m * (2 * lq * (1 + 2 * lq)) ≤ 5 * y ^ 4 * (2 * (3 * w153377 * y) * (1 + 2 * (3 * w153377 * y))) :=
    mul_le_mul w508645 hB1 (by positivity) (by positivity)
  have h2 := mul_le_mul h1 hT (by positivity) (by positivity)
  have h3 : w082622 * (2 * (y ^ 2) ^ 2) * (y ^ 2 * Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1))) ≤
      w988597 * (2 * (y ^ 2) ^ 2) * (22 * d * w153377 * y ^ 3) :=
    mul_le_mul (mul_le_mul_of_nonneg_right w497336 (by positivity)) w344415 (by positivity) (by positivity)
  have hK : 0 ≤ 30 * w153377 * y ^ 8 * (11 * d * w327192 + 22 * d * w153377) := by positivity
  have h7 : 1 + 6 * w153377 * y ≤ 7 * w153377 * y := by linarith
  have h4 : 5 * y ^ 4 * (2 * (3 * w153377 * y) * (1 + 2 * (3 * w153377 * y))) *
      (11 * d * w327192 * y ^ 3 + 22 * d * w153377 * y ^ 3) ≤
      210 * w153377 ^ 2 * (11 * d * w327192 + 22 * d * w153377) * y ^ 9 :=
    calc _ = 30 * w153377 * y ^ 8 * (11 * d * w327192 + 22 * d * w153377) * (1 + 6 * w153377 * y) := by ring
      _ ≤ 30 * w153377 * y ^ 8 * (11 * d * w327192 + 22 * d * w153377) * (7 * w153377 * y) :=
          mul_le_mul_of_nonneg_left h7 hK
      _ = _ := by ring
  have hy2 : 1 ≤ y ^ 2 := by linarith
  have h5 : w988597 * (2 * (y ^ 2) ^ 2) * (22 * d * w153377 * y ^ 3) ≤ 44 * d * w153377 * w988597 * y ^ 9 :=
    calc _ = 44 * d * w153377 * w988597 * y ^ 7 * 1 := by ring
      _ ≤ 44 * d * w153377 * w988597 * y ^ 7 * y ^ 2 := mul_le_mul_of_nonneg_left hy2 (by positivity)
      _ = _ := by ring
  have w911673 : C * y ^ 9 ≤ y * y ^ 9 := mul_le_mul_of_nonneg_right w567796 (by positivity)
  have w376869 : (y ^ 2) ^ 5 = y * y ^ 9 := by ring
  have w004267 : 210 * w153377 ^ 2 * (11 * d * w327192 + 22 * d * w153377) * y ^ 9 + 44 * d * w153377 * w988597 * y ^ 9 = C * y ^ 9 := by
    rw [w517777]; ring
  linarith

end w920300.w717963

end
