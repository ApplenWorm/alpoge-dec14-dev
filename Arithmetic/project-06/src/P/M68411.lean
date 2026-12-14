module

public import P.M53332
public import P.M03765

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w560912.w927665
variable {L : Type*} [w694147 L]

theorem v154376 (x y : w560912 L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (w663959 x y) :=
  (w317781 x y).integrable_mul (w039952 x y)

theorem w933449 (x : w560912 L) : w673397 x x = ∫ a, a ^ 2 ∂x.v008408 := by
  rw [w673397, w494806, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem w041703 (x y : w560912 L) : w673397 x x = ∫ p, p.1 ^ 2 ∂w663959 x y := by
  rw [w933449, ← w687610 x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem w097041 (x y : w560912 L) : w673397 y y = ∫ p, p.2 ^ 2 ∂w663959 x y := by
  rw [w933449, ← w362420 x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem w509776 (x y : w560912 L) (α β γ : ℝ) :
    ∫ p, (α * p.1 ^ 2 + β * p.2 ^ 2 + γ * (p.1 * p.2)) ∂w663959 x y = α * w673397 x x + β * w673397 y y + γ * w673397 x y := by
  have h₁ := (w317781 x y).integrable_sq.const_mul α
  have h₂ := (w039952 x y).integrable_sq.const_mul β
  have h₃ : Integrable (fun p : ℝ × ℝ => α * p.1 ^ 2 + β * p.2 ^ 2) (w663959 x y) := h₁.add h₂
  rw [integral_add h₃ ((v154376 x y).const_mul γ), integral_add h₁ h₂, integral_const_mul,
    integral_const_mul, integral_const_mul, ← w041703, ← w097041, ← w673397]

theorem w561736 (x y : w560912 L) : dist x y ^ 2 = w673397 x x + w673397 y y - 2 * w673397 x y := by
  calc dist x y ^ 2 = ∫ p, (1 * p.1 ^ 2 + 1 * p.2 ^ 2 + -2 * (p.1 * p.2)) ∂w663959 x y := by
        rw [w375710]; congr 1; ext p; ring
    _ = w673397 x x + w673397 y y - 2 * w673397 x y := by rw [w509776]; ring

theorem w486635 (s t : ℝ≥0) (x y : w560912 L) : w673397 (v563462 s x) (v563462 t y) = s * t * w673397 x y := by
  rw [w673397, w895427, integral_map (by fun_prop) (by fun_prop), w673397, ← integral_const_mul]
  congr 1; ext p; ring

theorem w955736 (x : w560912 L) : v563462 1 x = x := by ext a; simp [w994537]

theorem w276333 (x : w560912 L) : v563462 0 x = const 0 := by ext a; simp [w994537]

theorem w050970 (t : ℝ≥0) (x y : w560912 L) : w673397 x (v563462 t y) = t * w673397 x y := by
  simpa [w955736] using w486635 1 t x y

theorem w938320 (x : w560912 L) : w673397 x (const 0) = 0 := by
  simpa [w276333] using w050970 0 x x

theorem w656578 (x : w560912 L) : dist x (const 0) ^ 2 = w673397 x x := by
  rw [w561736, w938320, w938320]; ring

theorem w830909 (x y : w560912 L) : w673397 (v078602 x y) (v078602 x y) = w673397 x x + w673397 y y + 2 * w673397 x y := by
  calc w673397 (v078602 x y) (v078602 x y) = ∫ p, (1 * p.1 ^ 2 + 1 * p.2 ^ 2 + 2 * (p.1 * p.2)) ∂w663959 x y := by
        rw [w933449, w862918, integral_map (by fun_prop) (by fun_prop)]; congr 1; ext p; ring
    _ = w673397 x x + w673397 y y + 2 * w673397 x y := by rw [w509776]; ring

theorem w504928 (x y : w560912 L) : w673397 x (v078602 x y) = w673397 x x + w673397 x y := by
  calc w673397 x (v078602 x y) = ∫ p, (1 * p.1 ^ 2 + 0 * p.2 ^ 2 + 1 * (p.1 * p.2)) ∂w663959 x y := by
        rw [w673397, w793837, integral_map (by fun_prop) (by fun_prop)]; congr 1; ext p; ring
    _ = w673397 x x + w673397 x y := by rw [w509776]; ring

theorem v257266 : v767560 (w560912 L) := by
  have := v452909 (L := L)
  refine v767560.w878157 w905942 fun x hx y hy => ⟨v563462 (1 / 2) (v078602 x y), fun z _ => ?_⟩
  have w814898 := w183086 z hx hy
  rw [w561736, w561736, w561736, w561736, w486635, w050970, w830909]
  push_cast
  linarith

theorem w374550 (s t : ℝ≥0) (x : w560912 L) : v563462 (s * t) x = v563462 s (v563462 t x) := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [zero_mul, w276333, w276333]
  ext a
  rcases eq_or_ne t 0 with rfl | ht
  · have pos : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
    rw [mul_zero, w276333, w803702 hs, w683294, w683294]
    simp only [div_le_iff₀ pos, zero_mul]
  · rw [w803702 (mul_ne_zero hs ht), w803702 hs, w803702 ht, NNReal.coe_mul, div_div]

theorem w352072 (t : ℝ≥0) (x y : w560912 L) : dist (v563462 t x) (v563462 t y) = t * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, w561736, w561736, w486635, w486635, w486635]
  ring

theorem w731190 (s t : ℝ≥0) (x : w560912 L) :
    dist (v563462 s x) (v563462 t x) = |(s:ℝ) - t| * dist x (const 0) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, sq_abs, w656578, w561736, w486635,
    w486635, w486635]
  ring

theorem w163662 (x y : w560912 L) : dist x (v563462 (1 / 2) (v078602 x y)) = 1 / 2 * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, w561736, w561736, w486635, w050970,
    w830909, w504928]
  push_cast
  ring

end w560912.w927665
end w357961
