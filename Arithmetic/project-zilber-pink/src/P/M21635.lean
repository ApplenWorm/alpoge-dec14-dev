import Mathlib

namespace v648205.w838313.v821188

open Complex MeasureTheory Filter Topology

private lemma w876057 (y b x : ℝ) :
    Complex.exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) * Complex.exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) =
      Complex.exp (-((Real.pi * y : ℝ) : ℂ) * (x : ℂ) ^ 2 + (-2 * Real.pi * b * I) * x + 0) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma w540066 (y : ℝ) (hy : 0 < y) : 0 < (((Real.pi * y : ℝ) : ℂ)).re := by
  rw [Complex.ofReal_re]
  positivity

theorem w583219 (y : ℝ) (hy : 0 < y) (b : ℝ) :
    Integrable fun x : ℝ ↦
      exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) * exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) := by
  have h : (fun x : ℝ ↦
      exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) * exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I)) =
      fun x : ℝ ↦ Complex.exp (-((Real.pi * y : ℝ) : ℂ) * (x : ℂ) ^ 2 +
        (-2 * Real.pi * b * I) * x + 0) := funext (w876057 y b)
  rw [h]
  exact integrable_cexp_quadratic (w540066 y hy) _ _

theorem w091129 (y : ℝ) (hy : 0 < y) (b : ℝ) :
    ∫ x : ℝ, exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) * exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) =
      ((y ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * exp (-((Real.pi * y⁻¹ * b ^ 2 : ℝ) : ℂ)) := by
  simp_rw [w876057 y b]
  have w795422 : (-((Real.pi * y : ℝ) : ℂ)).re < 0 := by
    rw [Complex.neg_re]; exact neg_neg_of_pos (w540066 y hy)
  rw [integral_cexp_quadratic w795422]
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  congr 1
  · have h1 : (Real.pi : ℂ) / - -((Real.pi * y : ℝ) : ℂ) = ((y⁻¹ : ℝ) : ℂ) := by
      push_cast
      field_simp
    have h2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, ← Complex.ofReal_cpow (inv_nonneg.2 hy.le)]
    congr 1
    rw [Real.inv_rpow hy.le, neg_div, Real.rpow_neg hy.le]
  · push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring_nf

private lemma w222115 (y b x : ℝ) :
    ‖Complex.exp (-((Real.pi * y : ℝ) : ℂ) * (x : ℂ) ^ 2 + (-2 * Real.pi * b * I) * x + 0)‖ =
      Real.exp (-(Real.pi * y) * x ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [pow_two]

private lemma w935449 (y : ℝ) (hy : 0 < y) (b : ℝ) (l : Filter ℝ)
    (hl : Tendsto (fun x : ℝ ↦ x ^ 2) l atTop) :
    Tendsto (fun x : ℝ ↦
      Complex.exp (-((Real.pi * y : ℝ) : ℂ) * (x : ℂ) ^ 2 + (-2 * Real.pi * b * I) * x + 0)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [w222115]
  have hneg : -(Real.pi * y) < 0 := by
    have : 0 < Real.pi * y := by positivity
    linarith
  exact Real.tendsto_exp_atBot.comp (hl.const_mul_atTop_of_neg hneg)

private lemma w359872 (a c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (-a * (t : ℂ) ^ 2 + c * t + 0))
      ((-2 * a * x + c) * Complex.exp (-a * (x : ℂ) ^ 2 + c * x + 0)) x := by
  have h : HasDerivAt (fun z : ℂ ↦ Complex.exp (-a * z ^ 2 + c * z + 0))
      ((-2 * a * x + c) * Complex.exp (-a * (x : ℂ) ^ 2 + c * x + 0)) (x : ℂ) := by
    have := ((((hasDerivAt_pow 2 (x : ℂ)).const_mul (-a)).add
      ((hasDerivAt_id (x : ℂ)).const_mul c)).add_const 0).cexp
    refine HasDerivAt.congr_deriv (f := fun z : ℂ ↦ Complex.exp (-a * z ^ 2 + c * z + 0)) this ?_
    simp only [id, Pi.add_apply]
    push_cast
    ring_nf
  exact h.comp_ofReal

theorem w975814 (y : ℝ) (hy : 0 < y) (b : ℝ) :
    Integrable fun x : ℝ ↦ (x : ℂ) *
      exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) * exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) := by
  have hg := (integrable_mul_cexp_neg_mul_sq (w540066 y hy)).norm
  refine hg.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  have h1 : exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) = Complex.exp (-((Real.pi * y : ℝ) : ℂ) * (x : ℂ) ^ 2) := by
    congr 1
    push_cast
    ring
  have h2 : exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) = Complex.exp (((-(2 * Real.pi * (x * b)) : ℝ) : ℂ) * I) := by
    push_cast
    ring_nf
  rw [mul_assoc, norm_mul, norm_mul, h1, h2, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul]

theorem w824421 (y : ℝ) (hy : 0 < y) (b : ℝ) :
    ∫ x : ℝ, (x : ℂ) * exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) *
        exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) =
      -I * ((y ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * (b : ℂ) * exp (-((Real.pi * y⁻¹ * b ^ 2 : ℝ) : ℂ)) := by
  have w745081 : ∀ x : ℝ, (x : ℂ) * exp (-((Real.pi * y * x ^ 2 : ℝ) : ℂ)) *
      exp (-((2 * Real.pi * (x * b) : ℝ) : ℂ) * I) = (x : ℂ) *
      Complex.exp (-((Real.pi * y : ℝ) : ℂ) * (x : ℂ) ^ 2 + (-2 * Real.pi * b * I) * x + 0) := by
    intro x
    rw [mul_assoc, w876057]
  have hI := w975814 y hy b
  have w513829 := w583219 y hy b
  have w353089 := w091129 y hy b
  simp_rw [w876057 y b] at w513829 w353089
  simp_rw [w745081] at hI ⊢
  set a : ℂ := ((Real.pi * y : ℝ) : ℂ) with ha
  set c : ℂ := -2 * Real.pi * b * I with hc
  have hd := integral_of_hasDerivAt_of_tendsto (w359872 a c)
    (by
      have : (fun x : ℝ ↦ (-2 * a * x + c) * Complex.exp (-a * (x : ℂ) ^ 2 + c * x + 0)) =
          fun x : ℝ ↦ (-2 * a) * ((x : ℂ) * Complex.exp (-a * (x : ℂ) ^ 2 + c * x + 0)) +
            c * Complex.exp (-a * (x : ℂ) ^ 2 + c * x + 0) := by
        funext x; ring
      rw [this]
      exact (hI.const_mul _).add (w513829.const_mul _))
    (w935449 y hy b atBot
      (((tendsto_pow_atTop two_ne_zero).comp tendsto_neg_atBot_atTop).congr fun x ↦ by simp))
    (w935449 y hy b atTop (tendsto_pow_atTop two_ne_zero))
  have key : ∫ x : ℝ, (-2 * a * x + c) * Complex.exp (-a * (x : ℂ) ^ 2 + c * x + 0) =
      (-2 * a) * (∫ x : ℝ, (x : ℂ) * Complex.exp (-a * (x : ℂ) ^ 2 + c * x + 0)) +
        c * (∫ x : ℝ, Complex.exp (-a * (x : ℂ) ^ 2 + c * x + 0)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hI.const_mul _) (w513829.const_mul _)]
    congr 1
    funext x
    ring
  rw [key, w353089, sub_zero] at hd
  have ha0 : a ≠ 0 := by
    rw [ha]; exact_mod_cast (by positivity : (0 : ℝ) < Real.pi * y).ne'
  have w050337 : ∫ x : ℝ, (x : ℂ) * Complex.exp (-a * (x : ℂ) ^ 2 + c * x + 0) =
      c / (2 * a) * (((y ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * exp (-((Real.pi * y⁻¹ * b ^ 2 : ℝ) : ℂ))) := by
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero two_ne_zero ha0)]
    linear_combination (-1 : ℂ) * hd
  rw [w050337]
  have h3 : y ^ (-(3 : ℝ) / 2) = y ^ (-(1 : ℝ) / 2) * y⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hy]
    norm_num
  rw [h3, ha, hc]
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

end v648205.w838313.v821188
