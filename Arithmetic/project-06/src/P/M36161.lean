module

public import P.M09732

@[expose] public section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961

theorem w222609 {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1) : Real.binEntropy q ≤ 2 * √q := by
  have first : q * Real.log q⁻¹ ≤ 2 * √q - 2 * q := by
    rcases h₀.eq_or_lt with rfl | h
    · simp
    have hs : 0 < √q := Real.sqrt_pos.2 h
    have hl := Real.log_le_sub_one_of_pos (inv_pos.2 hs)
    rw [← Real.sqrt_inv, Real.log_sqrt (inv_pos.2 h).le, Real.sqrt_inv] at hl
    have e : q * (√q)⁻¹ = √q := by rw [← div_eq_mul_inv, Real.div_sqrt]
    nlinarith
  have second : (1 - q) * Real.log (1 - q)⁻¹ ≤ q := by
    rcases h₁.eq_or_lt with rfl | h
    · simp
    have hs : 0 < 1 - q := sub_pos.2 h
    have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 hs)) hs.le
    rw [mul_sub, mul_inv_cancel₀ hs.ne'] at hl
    linarith
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  rw [Real.log_inv] at first second
  linarith

def w157601 : ℝ := ∫ z, z ^ 4 ∂gaussianReal 0 1

theorem w945435 (σ b : ℝ) {s : Set ℝ} (hs : ∀ z ∈ s, |b| ≤ |σ * z|) :
    b ^ 4 * (gaussianReal 0 1).real s ≤ σ ^ 4 * w157601 := by
  have int : Integrable (fun z : ℝ => z ^ 4) (gaussianReal 0 1) := by
    have := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (p := 4) (by norm_num)
    simpa [(by decide : Even 4).pow_abs] using this
  have h := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 1) (f := fun z => σ ^ 4 * z ^ 4)
    (.of_forall fun z => by positivity) (int.const_mul _) (b ^ 4)
  rw [integral_const_mul] at h
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun z hz => ?_) (by positivity)) h
  have := pow_le_pow_left₀ (abs_nonneg b) (hs z hz) 4
  rwa [(by decide : Even 4).pow_abs, (by decide : Even 4).pow_abs, mul_pow] at this

theorem w804411 (σ b : ℝ) :
    Real.binEntropy (w228818 σ b) * b ^ 2 ≤ 2 * √w157601 * σ ^ 2 := by
  have key : ∀ s : Set ℝ, (∀ z ∈ s, |b| ≤ |σ * z|) →
      Real.binEntropy ((gaussianReal 0 1).real s) * b ^ 2 ≤ 2 * √w157601 * σ ^ 2 := fun s hs => by
    have h := Real.sqrt_le_sqrt (w945435 σ b hs)
    have e : ∀ x : ℝ, √(x ^ 4) = x ^ 2 := fun x => by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg x)]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), e, e] at h
    have h' := w222609 (measureReal_nonneg (μ := gaussianReal 0 1) (s := s)) measureReal_le_one
    nlinarith [sq_nonneg b]
  rcases le_total 0 b with hb | hb
  · exact key _ fun z hz => by rw [abs_of_nonneg hb]; exact le_trans hz (le_abs_self _)
  · have hm : MeasurableSet {z : ℝ | b ≤ σ * z} := measurableSet_le measurable_const (by fun_prop)
    rw [w228818, ← Real.binEntropy_one_sub, ← probReal_compl_eq_one_sub hm]
    exact key _ fun z hz => by
      rw [abs_of_nonpos hb]
      exact (neg_le_neg (not_le.1 (show ¬b ≤ σ * z from hz)).le).trans (neg_le_abs _)

theorem w696420 {σ δ a b : ℝ} (hσ : 0 ≤ σ) (hδ : 0 < δ) (h : |b - a| ≤ δ) :
    Real.binEntropy (w228818 σ b) ≤ (3 + 4 * √w157601) * (1 + (a / (σ + δ)) ^ 2)⁻¹ := by
  have h₀ : 0 ≤ Real.binEntropy (w228818 σ b) := Real.binEntropy_nonneg measureReal_nonneg measureReal_le_one
  have h₁ : Real.binEntropy (w228818 σ b) ≤ 1 :=
    Real.binEntropy_le_log_two.trans ((Real.log_le_sub_one_of_pos two_pos).trans (by norm_num))
  have h₂ := w804411 σ b
  have hs : 0 < σ + δ := by positivity
  have ha : a ^ 2 ≤ 2 * b ^ 2 + 2 * δ ^ 2 := by
    have := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
    nlinarith [sq_nonneg (2 * b - a)]
  have w472162 : δ ^ 2 ≤ (σ + δ) ^ 2 := by gcongr; linarith
  have hσ' : √w157601 * σ ^ 2 ≤ √w157601 * (σ + δ) ^ 2 := by gcongr; linarith
  have h₃ : Real.binEntropy (w228818 σ b) * a ^ 2 ≤ (2 + 4 * √w157601) * (σ + δ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left ha h₀
    nlinarith [sq_nonneg δ]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_add, mul_one, div_pow, ← mul_div_assoc]
  have := (div_le_iff₀ (pow_pos hs 2)).2 h₃
  linarith

theorem w042757 {s : ℝ} (hs : 0 < s) : Integrable fun a : ℝ => (1 + (a / s) ^ 2)⁻¹ :=
  integrable_inv_one_add_sq.comp_div hs.ne'

theorem w080894 {s : ℝ} (hs : 0 < s) : ∫ a : ℝ, (1 + (a / s) ^ 2)⁻¹ = s * Real.pi := by
  rw [Measure.integral_comp_div (fun a : ℝ => (1 + a ^ 2)⁻¹), integral_univ_inv_one_add_sq, abs_of_pos hs,
    smul_eq_mul]

end w357961
