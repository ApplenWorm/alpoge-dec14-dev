module
public import P.M53530
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace w387988

open UpperHalfPlane Real Filter Topology

private lemma w322921 {z : ℍ} (hz : 5 / 6 ≤ z.im) :
    ‖Function.Periodic.qParam 1 (z : ℂ)‖ ≤ 1 / 100 := by
  rw [Function.Periodic.norm_qParam, div_one]
  have hπ := Real.pi_gt_three
  have h5 : 5 ≤ 2 * π * (z : ℂ).im := by
    have : (z : ℂ).im = z.im := rfl
    rw [this]; nlinarith
  have he : (100 : ℝ) ≤ Real.exp 5 := by
    have h1 := Real.exp_one_gt_d9
    have h2 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    calc (100 : ℝ) ≤ 2.7182818283 ^ 5 := by norm_num
      _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) h1.le 5
  calc Real.exp (-2 * π * (z : ℂ).im) ≤ Real.exp (-5) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp 5)⁻¹ := Real.exp_neg 5
    _ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) he

private lemma w902183 {q : ℂ} (hq : ‖q‖ ≤ 1 / 100) :
    49 / 50 ≤ ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ ∧ ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ ≤ 51 / 50 := by
  set r := ‖q‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg q
  have hlim :=
    ((ModularForm.multipliable_one_sub_pow (by linarith : ‖q‖ < 1)).hasProd.tendsto_prod_nat).norm
  have hS : ∀ N, ∑ n ∈ Finset.range N, r ^ (n + 1) ≤ 1 / 99 := by
    intro N
    have h1 : ∑ n ∈ Finset.range N, r ^ n ≤ (1 - r)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hr0 (by linarith)]
      exact (summable_geometric_of_lt_one hr0 (by linarith)).sum_le_tsum _
        (fun i _ => pow_nonneg hr0 i)
    have h2 : ∑ n ∈ Finset.range N, r ^ (n + 1) = r * ∑ n ∈ Finset.range N, r ^ n := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun n _ => by ring)
    have h3 : (1 - r)⁻¹ ≤ 100 / 99 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    rw [h2]
    calc r * ∑ n ∈ Finset.range N, r ^ n ≤ (1 / 100) * (100 / 99) :=
          mul_le_mul hq (h1.trans h3) (Finset.sum_nonneg (fun i _ => pow_nonneg hr0 i))
            (by norm_num)
      _ = 1 / 99 := by norm_num
  have w800715 : ∀ N, 1 - ∑ n ∈ Finset.range N, r ^ (n + 1) ≤
      ∏ n ∈ Finset.range N, ‖1 - q ^ (n + 1)‖ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have hx : r ^ (N + 1) ≤ 1 := pow_le_one₀ hr0 (by linarith)
      have h1 : 1 - r ^ (N + 1) ≤ ‖1 - q ^ (N + 1)‖ := by
        have := norm_sub_norm_le (1 : ℂ) (q ^ (N + 1))
        rwa [norm_one, norm_pow] at this
      have hS0 : 0 ≤ ∑ n ∈ Finset.range N, r ^ (n + 1) :=
        Finset.sum_nonneg (fun _ _ => pow_nonneg hr0 _)
      have hP0 : 0 ≤ ∏ n ∈ Finset.range N, ‖1 - q ^ (n + 1)‖ :=
        Finset.prod_nonneg (fun _ _ => norm_nonneg _)
      nlinarith [mul_le_mul ih h1 (by linarith) hP0, pow_nonneg hr0 (N + 1)]
  have w974735 : ∀ N, ∏ n ∈ Finset.range N, ‖1 - q ^ (n + 1)‖ ≤
      Real.exp (∑ n ∈ Finset.range N, r ^ (n + 1)) := by
    intro N
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun n _ => ?_)
    calc ‖1 - q ^ (n + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (n + 1)‖ := norm_sub_le _ _
      _ = r ^ (n + 1) + 1 := by rw [norm_one, norm_pow]; ring
      _ ≤ Real.exp (r ^ (n + 1)) := Real.add_one_le_exp _
  have w354342 : Real.exp (1 / 99) ≤ 51 / 50 := by
    have h := Real.add_one_le_exp (-(1 / 99 : ℝ))
    have hpos := Real.exp_pos (1 / 99 : ℝ)
    have h1 : Real.exp (1 / 99) * Real.exp (-(1 / 99)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith
  constructor
  · refine ge_of_tendsto' hlim (fun N => ?_)
    rw [norm_prod]
    linarith [w800715 N, hS N]
  · refine le_of_tendsto' hlim (fun N => ?_)
    rw [norm_prod]
    exact (w974735 N).trans ((Real.exp_le_exp.mpr (hS N)).trans w354342)

private lemma w220696 {z : ℍ}
    (hz : ‖Function.Periodic.qParam 1 (z : ℂ)‖ ≤ 1 / 100) :
    ‖Function.Periodic.qParam 1 (z : ℂ)‖ / 2 ≤ ‖ModularForm.discriminant z‖ ∧
      ‖ModularForm.discriminant z‖ ≤ 2 * ‖Function.Periodic.qParam 1 (z : ℂ)‖ := by
  obtain ⟨h1, h2⟩ := w902183 hz
  have w332400 : ‖Function.Periodic.qParam 24 (z : ℂ)‖ ^ 24 =
      ‖Function.Periodic.qParam 1 (z : ℂ)‖ := by
    rw [Function.Periodic.norm_qParam, Function.Periodic.norm_qParam, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hD : ‖ModularForm.discriminant z‖ = ‖Function.Periodic.qParam 1 (z : ℂ)‖ *
      ‖∏' n : ℕ, (1 - Function.Periodic.qParam 1 (z : ℂ) ^ (n + 1))‖ ^ 24 := by
    simp only [ModularForm.discriminant, ModularForm.eta, ModularForm.eta_q, norm_pow, norm_mul,
      mul_pow, w332400]
  set P := ‖∏' n : ℕ, (1 - Function.Periodic.qParam 1 (z : ℂ) ^ (n + 1))‖
  have hP1 : (1 : ℝ) / 2 ≤ P ^ 24 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 24)
  have hP2 : P ^ 24 ≤ 2 :=
    le_trans (pow_le_pow_left₀ (norm_nonneg _) h2 24) (by norm_num)
  have w190203 := norm_nonneg (Function.Periodic.qParam 1 (z : ℂ))
  constructor <;> rw [hD] <;> nlinarith

private lemma w233091 {z : ℍ} (hz : ‖Function.Periodic.qParam 1 (z : ℂ)‖ ≤ 1 / 100) :
    ‖ModularForm.E₄ z‖ ≤ 4 := by
  have hE := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) (by decide) z
  have hB : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
  set c : ℂ := Complex.exp (2 * π * Complex.I * z) with hc
  have w173639 : c = Function.Periodic.qParam 1 (z : ℂ) := by
    simp [hc, Function.Periodic.qParam]
  set r := ‖c‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r ≤ 1 / 100 := by rw [hr, w173639]; exact hz
  have hT : ‖∑' n : ℕ+, (ArithmeticFunction.sigma 3 n : ℂ) * c ^ (n : ℤ)‖ ≤
      r * (1 - 16 * r)⁻¹ := by
    simp_rw [zpow_natCast]
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (ArithmeticFunction.sigma 3 n : ℂ) * c ^ n)]
    refine tsum_of_norm_bounded
      ((hasSum_geometric_of_lt_one (by positivity) (by linarith)).mul_left r) ?_
    intro m
    rw [norm_mul, norm_pow, Complex.norm_natCast, ← hr]
    have h1 : (ArithmeticFunction.sigma 3 (m + 1) : ℝ) ≤ 16 ^ m := by
      have h2 := ArithmeticFunction.sigma_le_pow_succ 3 (m + 1)
      have h3 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
      have h4 : (m + 1) ^ (3 + 1) ≤ 16 ^ m := by
        calc (m + 1) ^ (3 + 1) ≤ (2 ^ m) ^ 4 := Nat.pow_le_pow_left h3 4
          _ = 16 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      exact_mod_cast h2.trans h4
    calc (ArithmeticFunction.sigma 3 (m + 1) : ℝ) * r ^ (m + 1) ≤ 16 ^ m * r ^ (m + 1) := by
          gcongr
      _ = r * (16 * r) ^ m := by ring
  have w745764 : ModularForm.E₄ z =
      1 + 240 * ∑' n : ℕ+, (ArithmeticFunction.sigma 3 n : ℂ) * c ^ (n : ℤ) := by
    change ModularForm.E (k := 4) (by norm_num) z = _
    rw [hE, hB]
    norm_num
  rw [w745764]
  have w306891 : r * (1 - 16 * r)⁻¹ ≤ 1 / 80 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
  calc ‖1 + 240 * ∑' n : ℕ+, (ArithmeticFunction.sigma 3 n : ℂ) * c ^ (n : ℤ)‖ ≤
        ‖(1 : ℂ)‖ + ‖(240 : ℂ)‖ * ‖∑' n : ℕ+, (ArithmeticFunction.sigma 3 n : ℂ) * c ^ (n : ℤ)‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ 1 + 240 * (1 / 80) := by
        rw [norm_one, show ‖(240 : ℂ)‖ = 240 by norm_num]
        linarith [hT.trans w306891]
    _ ≤ 4 := by norm_num

public theorem w787635 : w368432 := by
  intro p _ τ c₄ c₆ μ hp hτ w245098 hc
  obtain ⟨hμ, h4, w911673⟩ := w245098
  have hy0 := τ.im_pos
  have hy : 5 / 6 ≤ τ.im := by
    nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ]
  have hp1 : (5 : ℝ) ≤ p := by exact_mod_cast hp
  set w257421 := w663149 p • τ with w546120
  have hyp : w257421.im = p * τ.im := by
    rw [w546120, UpperHalfPlane.pos_real_im]; rfl
  have hyp' : 5 / 6 ≤ w257421.im := by rw [hyp]; nlinarith
  obtain ⟨w289730, -⟩ := w220696 (w322921 hy)
  obtain ⟨-, w427730⟩ := w220696 (w322921 hyp')
  have hE := w233091 (w322921 hy)
  have hr : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ = Real.exp (-(2 * π * τ.im)) := by
    rw [Function.Periodic.norm_qParam, div_one]; congr 1; simp
  have hrp : ‖Function.Periodic.qParam 1 (w257421 : ℂ)‖ = Real.exp (-(2 * π * (p * τ.im))) := by
    rw [Function.Periodic.norm_qParam, div_one, ← hyp]; congr 1; simp
  rw [hr] at w289730
  rw [hrp] at w427730
  set A := Real.exp (-(2 * π * τ.im)) with hA
  set B := Real.exp (-(2 * π * (p * τ.im))) with hB
  have w671926 : 0 < A := Real.exp_pos _
  have hB0 : 0 < B := Real.exp_pos _
  have w853198 : 0 < ‖ModularForm.discriminant τ‖ := by linarith
  have w731165 : 0 < ‖ModularForm.discriminant w257421‖ :=
    norm_pos_iff.mpr (ModularForm.discriminant_ne_zero w257421)
  have hj : 1728 * c₄ ^ 3 / (c₄ ^ 3 - c₆ ^ 2) =
      ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ := by
    have hD := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ
    have w647932 := ModularForm.discriminant_ne_zero τ
    have hden : c₄ ^ 3 - c₆ ^ 2 = μ ^ 12 * (1728 * ModularForm.discriminant τ) := by
      rw [h4, w911673, hD]; ring
    rw [hden, h4]
    field_simp
  have w500233 : (128 : ℝ) ≤ Real.exp 10 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    calc (128 : ℝ) ≤ 2 ^ 10 := by norm_num
      _ ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
  have w061180 : ‖1728 * c₄ ^ 3 / (c₄ ^ 3 - c₆ ^ 2)‖ ≤ Real.exp (2 * π * τ.im + 10) := by
    rw [hj, norm_div, norm_pow, div_le_iff₀ w853198]
    have w008945 : ‖ModularForm.E₄ τ‖ ^ 3 ≤ 64 := by
      calc ‖ModularForm.E₄ τ‖ ^ 3 ≤ 4 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hE 3
        _ = 64 := by norm_num
    have hmul : Real.exp (2 * π * τ.im + 10) * (A / 2) = Real.exp 10 / 2 := by
      rw [hA, mul_div_assoc', ← Real.exp_add]; ring_nf
    have hX : 0 ≤ Real.exp (2 * π * τ.im + 10) := (Real.exp_pos _).le
    calc ‖ModularForm.E₄ τ‖ ^ 3 ≤ 64 := w008945
      _ ≤ Real.exp 10 / 2 := by linarith
      _ = Real.exp (2 * π * τ.im + 10) * (A / 2) := hmul.symm
      _ ≤ Real.exp (2 * π * τ.im + 10) * ‖ModularForm.discriminant τ‖ :=
          mul_le_mul_of_nonneg_left w289730 hX
  have hL : Real.log (max 1 ‖1728 * c₄ ^ 3 / (c₄ ^ 3 - c₆ ^ 2)‖) ≤ 2 * π * τ.im + 10 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    exact max_le (Real.one_le_exp (by positivity)) w061180
  have hlr : w285655 τ (![0, 1] : Fin 2 → ZMod p) =
      ModularForm.discriminant τ / ((p : ℂ) ^ 12 * ModularForm.discriminant w257421) := by
    simp [w285655, w546120]
  have hP0 : (0 : ℝ) < (p : ℝ) ^ 12 := by positivity
  have w800715 : A / 2 / ((p : ℝ) ^ 12 * (2 * B)) ≤ ‖w285655 τ (![0, 1] : Fin 2 → ZMod p)‖ := by
    rw [hlr, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
    exact div_le_div₀ (by linarith) w289730 (mul_pos hP0 w731165)
      (mul_le_mul_of_nonneg_left w427730 hP0.le)
  have w463900 : Real.log A - Real.log 2 - (12 * Real.log p + (Real.log 2 + Real.log B)) ≤
      Real.log ‖w285655 τ (![0, 1] : Fin 2 → ZMod p)‖ := by
    have h := Real.log_le_log (by positivity) w800715
    rw [Real.log_div (div_pos w671926 two_pos).ne' (mul_pos hP0 (mul_pos two_pos hB0)).ne',
      Real.log_div w671926.ne' two_ne_zero, Real.log_mul hP0.ne' (mul_pos two_pos hB0).ne',
      Real.log_mul two_ne_zero hB0.ne', Real.log_pow] at h
    push_cast at h
    exact h
  rw [hA, hB, Real.log_exp, Real.log_exp] at w463900
  have w800614 : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) (by linarith)
  have w424931 : ((p : ℝ) - 1) * (Real.log (max 1 ‖1728 * c₄ ^ 3 / (c₄ ^ 3 - c₆ ^ 2)‖) - 10) ≤
      ((p : ℝ) - 1) * (2 * π * τ.im) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have w203211 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith [w424931, w463900, w800614]

end w387988
