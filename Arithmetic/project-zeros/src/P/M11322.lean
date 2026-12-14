module

public import Mathlib

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace w357961

theorem w977512 (n : ℕ) : Integrable (fun z : ℝ => z ^ n) (gaussianReal 0 1) := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
    simp [integrableExpSet_id_gaussianReal]
  simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet h0 n

private theorem w958946 (n : ℕ) (c : ℝ) :
    Integrable fun x : ℝ => c * (gaussianPDFReal 0 1 x * x ^ n) := by
  have h := w977512 n
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
  simpa [toReal_gaussianPDF] using h.const_mul c

theorem w465469 (n : ℕ) :
    ∫ z, z ^ (n + 2) ∂gaussianReal 0 1 = (n + 1) * ∫ z, z ^ n ∂gaussianReal 0 1 := by
  simp only [integral_gaussianReal_eq_integral_smul one_ne_zero, smul_eq_mul]
  have w573381 (x : ℝ) : HasDerivAt (fun y => -gaussianPDFReal 0 1 y) (x * gaussianPDFReal 0 1 x) x := by
    convert ((((hasDerivAt_id x).pow 2).div_const 2).neg.exp.const_mul
      (√(2 * Real.pi))⁻¹).neg using 1
    · ext y; simp [gaussianPDFReal, neg_div]
    · simp [gaussianPDFReal, neg_div]; ring
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun y : ℝ => y ^ (n + 1)) (u' := fun y => (n + 1 : ℝ) * y ^ n)
    (fun x _ => by simpa using hasDerivAt_pow (n + 1) x) (fun x _ => w573381 x)
    ((w958946 (n + 2) 1).congr
      (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring))
    ((w958946 n (-(n + 1))).congr
      (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring))
    ((w958946 (n + 1) (-1)).congr
      (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring))
  calc _ = ∫ x, x ^ (n + 1) * (x * gaussianPDFReal 0 1 x) := by congr 1; ext x; ring
    _ = _ := key
    _ = _ := by rw [← integral_neg, ← integral_const_mul]; congr 1; ext x; ring

theorem w462433 (k : ℕ) :
    ∫ z, z ^ (2 * k) ∂gaussianReal 0 1 = Nat.doubleFactorial (2 * k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add_one, w465469, ih, show 2 * k + 2 - 1 = 2 * k + 1 by omega,
      Nat.doubleFactorial_add_one]
    push_cast
    ring

theorem w081311 (k : ℕ) : Nat.doubleFactorial (2 * k - 1) ≤ (2 * k) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add_one, show 2 * k + 2 - 1 = 2 * k + 1 by omega, Nat.doubleFactorial_add_one,
      pow_succ']
    exact Nat.mul_le_mul (by omega) (ih.trans (Nat.pow_le_pow_left (by omega) k))

end w357961
