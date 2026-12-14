module
public import P.M09732

@[expose] public section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961

private lemma w773469 {x : ℝ} (hx : 0 ≤ x) : -x * Real.log x ≤ 1 - x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  · have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hx) hx.le
    have e : x * (1 - x⁻¹) = x - 1 := by field_simp
    linarith

theorem w222609 {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1) :
    Real.binEntropy q ≤ 2 * √q := by
  have hs := Real.sqrt_nonneg q
  have hsq : √q * √q = q := Real.mul_self_sqrt h₀
  have e1 := w773469 hs
  rw [Real.log_sqrt h₀] at e1
  have e2 := w773469 (sub_nonneg.2 h₁)
  have h := mul_le_mul_of_nonneg_left e1 hs
  have w694113 : -q * Real.log q = 2 * (√q * (-√q * (Real.log q / 2))) := by
    linear_combination (Real.log q) * hsq
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  nlinarith

def w157601 : ℝ := ∫ z, z ^ 4 ∂gaussianReal 0 1

theorem w945435 (σ b : ℝ) {s : Set ℝ} (hs : ∀ z ∈ s, |b| ≤ |σ * z|) :
    b ^ 4 * (gaussianReal 0 1).real s ≤ σ ^ 4 * w157601 := by
  have h4 : MemLp id ((4 : ℕ) : ℝ≥0∞) (gaussianReal 0 1) := by
    simpa using memLp_id_gaussianReal (μ := 0) (v := 1) 4
  have hint : Integrable (fun z : ℝ => z ^ 4) (gaussianReal 0 1) :=
    (h4.integrable_norm_pow (by norm_num)).congr
      (ae_of_all _ fun z => by simp [Real.norm_eq_abs, (by decide : Even 4).pow_abs])
  have hsub : s ⊆ {z | b ^ 4 ≤ σ ^ 4 * z ^ 4} := fun z hz => by
    simpa [abs_mul, mul_pow, (by decide : Even 4).pow_abs] using
      pow_le_pow_left₀ (abs_nonneg b) (hs z hz) 4
  calc b ^ 4 * (gaussianReal 0 1).real s
      ≤ b ^ 4 * (gaussianReal 0 1).real {z | b ^ 4 ≤ σ ^ 4 * z ^ 4} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)
    _ ≤ ∫ z, σ ^ 4 * z ^ 4 ∂gaussianReal 0 1 := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun z => by positivity) (hint.const_mul (σ ^ 4)) (b ^ 4)
    _ = σ ^ 4 * w157601 := by rw [integral_const_mul]; rfl

private lemma w605248 {σ b : ℝ} {s : Set ℝ} (hs : ∀ z ∈ s, |b| ≤ |σ * z|) :
    Real.binEntropy ((gaussianReal 0 1).real s) * b ^ 2 ≤ 2 * √w157601 * σ ^ 2 := by
  have h := Real.sqrt_le_sqrt (w945435 σ b hs)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    show b ^ 4 = (b ^ 2) ^ 2 by ring, show σ ^ 4 = (σ ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h
  have hH := w222609 (q := (gaussianReal 0 1).real s)
    measureReal_nonneg measureReal_le_one
  nlinarith [mul_le_mul_of_nonneg_right hH (sq_nonneg b)]

theorem w804411 (σ b : ℝ) :
    Real.binEntropy (w228818 σ b) * b ^ 2 ≤ 2 * √w157601 * σ ^ 2 := by
  rcases le_or_gt 0 b with hb | hb
  · exact w605248 fun z (hz : b ≤ σ * z) => by
      rwa [abs_of_nonneg hb, abs_of_nonneg (hb.trans hz)]
  · have hm : MeasurableSet {z : ℝ | b ≤ σ * z} :=
      measurableSet_le measurable_const (measurable_id.const_mul σ)
    rw [show w228818 σ b = 1 - (gaussianReal 0 1).real {z : ℝ | b ≤ σ * z}ᶜ by
      rw [measureReal_compl hm, probReal_univ, w228818]; ring, Real.binEntropy_one_sub]
    refine w605248 fun z hz => ?_
    have hz : σ * z < b := not_le.1 hz
    rw [abs_of_neg hb, abs_of_neg (hz.trans hb)]; linarith

theorem w696420 {σ δ a b : ℝ} (hσ : 0 ≤ σ) (hδ : 0 < δ) (h : |b - a| ≤ δ) :
    Real.binEntropy (w228818 σ b) ≤ (3 + 4 * √w157601) * (1 + (a / (σ + δ)) ^ 2)⁻¹ := by
  have w954584 := w804411 σ b
  set H := Real.binEntropy (w228818 σ b)
  have w152520 : 0 ≤ H := Real.binEntropy_nonneg measureReal_nonneg measureReal_le_one
  have w119855 : H ≤ 1 := Real.binEntropy_le_log_two.trans (by linarith [Real.log_two_lt_d9])
  have w469865 : (b - a) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have ha : a ^ 2 ≤ 2 * b ^ 2 + 2 * δ ^ 2 := by nlinarith [sq_nonneg (2 * b - a)]
  have h3 : σ ^ 2 ≤ (σ + δ) ^ 2 := by nlinarith
  have key : H * a ^ 2 ≤ (2 + 4 * √w157601) * (σ + δ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left ha w152520, mul_le_mul_of_nonneg_right w119855 (sq_nonneg δ),
      mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg w157601)]
  have hq : H * (a / (σ + δ)) ^ 2 ≤ 2 + 4 * √w157601 := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]; exact key
  rw [le_mul_inv_iff₀ (by positivity)]; linarith

theorem w042757 {s : ℝ} (hs : 0 < s) :
    Integrable fun a : ℝ => (1 + (a / s) ^ 2)⁻¹ := integrable_inv_one_add_sq.comp_div hs.ne'

theorem w080894 {s : ℝ} (hs : 0 < s) :
    ∫ a : ℝ, (1 + (a / s) ^ 2)⁻¹ = s * Real.pi := by
  rw [Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹) s, integral_univ_inv_one_add_sq,
    abs_of_pos hs, smul_eq_mul]

end w357961
