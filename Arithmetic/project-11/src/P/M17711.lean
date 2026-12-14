import P.M42929

noncomputable section
namespace w403962.w560503.w338905
open w439130 w439130.v447140 w439130.v447140.v804606
open Finset
open scoped ENNReal

private theorem w560068 (n : ℕ) (f : Fin n → ℕ → ℝ≥0∞) :
    ∑' a : Fin n → ℕ, ∏ v, f v (a v) = ∏ v, ∑' k, f v k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => ℕ).tsum_eq, ENNReal.tsum_prod', Fin.prod_univ_succ]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left, ih (fun j => f j.succ), ENNReal.tsum_mul_right]

private theorem w745657 {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    (1 - Real.exp (-(c * t)))⁻¹ ≤ Real.exp (c * t) / c * (1 - Real.exp (-t))⁻¹ := by
  have hct : 0 < c * t := mul_pos hc ht
  have hA : 0 < 1 - Real.exp (-(c * t)) := by
    have := Real.exp_lt_exp.2 (neg_lt_zero.2 hct); rw [Real.exp_zero] at this; linarith
  have hB : 0 < 1 - Real.exp (-t) := by
    have := Real.exp_lt_exp.2 (neg_lt_zero.2 ht); rw [Real.exp_zero] at this; linarith
  have hE : Real.exp (c * t) * Real.exp (-(c * t)) = 1 := by rw [← Real.exp_add]; simp
  have w129952 : Real.exp (c * t) * (1 - Real.exp (-(c * t))) = Real.exp (c * t) - 1 := by
    rw [mul_sub, mul_one, hE]
  have h1 := Real.add_one_le_exp (-t)
  have h2 := Real.add_one_le_exp (c * t)
  have h3 : c * (1 - Real.exp (-t)) ≤ c * t := mul_le_mul_of_nonneg_left (by linarith) hc.le
  rw [div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ hA (mul_pos hc hB), w129952]
  linarith

private theorem w654219 {p : ℝ} (hp : 2 ≤ p) (m : ℕ) :
    ∑ j ∈ range (m + 1), p ^ j ≤ 2 * p ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    have : 0 ≤ p ^ m := by positivity
    nlinarith

theorem w518264 : w340040 := by
  intro p m θ c hp hθ hc
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  set y : Fin (m + 1) → ℝ := fun j => (p : ℝ) ^ (j : ℕ) / (θ * (p : ℝ) ^ m) with hy
  have hy0 : ∀ j, 0 < y j := fun j => by simp only [hy]; positivity
  have hA : ∀ d : ℝ, 0 < d → ∀ j, 0 < 1 - Real.exp (-(d * y j)) := fun d hd j => by
    have := Real.exp_lt_exp.2 (neg_lt_zero.2 (mul_pos hd (hy0 j)))
    rw [Real.exp_zero] at this; linarith
  have w220495 : ∀ (d : ℝ) (α : Fin (m + 1) → ℕ),
      ENNReal.ofReal (Real.exp (-(d * w355209 p α / (θ * p ^ m)))) =
      ∏ j, ENNReal.ofReal (Real.exp (-(d * y j))) ^ α j := by
    intro d α
    have hj : ∀ j, ENNReal.ofReal (Real.exp (-(d * y j))) ^ α j =
        ENNReal.ofReal (Real.exp (α j * -(d * y j))) := fun j => by
      rw [Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_nonneg _)]
    rw [prod_congr rfl (fun j _ => hj j), ← ENNReal.ofReal_prod_of_nonneg
        (fun j _ => Real.exp_nonneg _),
      ← Real.exp_sum]
    congr 2
    simp only [w355209, hy]
    push_cast
    rw [mul_sum, sum_div, ← sum_neg_distrib]
    exact sum_congr rfl (fun j _ => by ring)
  have w749115 : ∀ d : ℝ, 0 < d → w424600 p m θ d =
      ENNReal.ofReal (∏ j, (1 - Real.exp (-(d * y j)))⁻¹) := by
    intro d hd
    simp only [w424600]
    simp_rw [w220495 d]
    rw [w560068 (m + 1) (fun j k => ENNReal.ofReal (Real.exp (-(d * y j))) ^ k),
      ENNReal.ofReal_prod_of_nonneg (fun j _ => (inv_pos.2 (hA d hd j)).le)]
    refine prod_congr rfl (fun j _ => ?_)
    rw [ENNReal.tsum_geometric, ENNReal.ofReal_inv_of_pos (hA d hd j),
        ENNReal.ofReal_sub _ (Real.exp_nonneg _),
      ENNReal.ofReal_one]
  have hM : 0 < ∏ j, (1 - Real.exp (-(1 * y j)))⁻¹ := prod_pos fun j _ => inv_pos.2 (hA 1 one_pos j)
  have hsum : ∑ j, c * y j ≤ 2 * c / θ := by
    have hs := w654219 (show (2 : ℝ) ≤ p by exact_mod_cast hp) m
    have w527694 : 0 < θ * (p : ℝ) ^ m := by positivity
    rw [← mul_sum]
    simp only [hy]
    rw [← sum_div, Fin.sum_univ_eq_sum_range (fun j => (p : ℝ) ^ j) (m + 1), mul_div_assoc',
      div_le_div_iff₀ w527694 hθ]
    have := mul_le_mul_of_nonneg_left hs (mul_pos hc hθ).le
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [w749115 1 one_pos]; exact (ENNReal.ofReal_pos.2 hM).ne'
  · rw [w749115 1 one_pos]; exact ENNReal.ofReal_ne_top
  · rw [w749115 c hc, w749115 1 one_pos, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc ∏ j, (1 - Real.exp (-(c * y j)))⁻¹
        ≤ ∏ j, (Real.exp (c * y j) / c * (1 - Real.exp (-(1 * y j)))⁻¹) :=
          prod_le_prod₀ (fun j _ => (inv_pos.2 (hA c hc j)).le)
            (fun j _ => by rw [one_mul]; exact w745657 hc (hy0 j))
      _ = (∏ j, Real.exp (c * y j) / c) * ∏ j, (1 - Real.exp (-(1 * y j)))⁻¹ := prod_mul_distrib
      _ ≤ Real.exp (2 * c / θ) / c ^ (m + 1) * ∏ j, (1 - Real.exp (-(1 * y j)))⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ hM.le
          rw [prod_div_distrib, ← Real.exp_sum, prod_const, card_univ, Fintype.card_fin]
          exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 hsum) (by positivity)

end w403962.w560503.w338905
