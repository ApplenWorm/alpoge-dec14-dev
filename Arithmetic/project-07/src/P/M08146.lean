module
public import P.M59015
public import P.M16071

@[expose] public section

namespace w387988

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma w920583 {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) : 1 / 2 ≤ τ.im := by
  have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  have hpos := τ.im_pos
  nlinarith

private lemma w440117 : (108000 : ℝ) ≤ Real.exp 100 := by
  have w492433 : (26 : ℝ) ≤ Real.exp 25 := by linarith [Real.add_one_le_exp (25 : ℝ)]
  have w033666 : Real.exp 100 = Real.exp 25 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [w033666]
  calc (108000 : ℝ) ≤ 26 ^ 4 := by norm_num
    _ ≤ Real.exp 25 ^ 4 := pow_le_pow_left₀ (by norm_num) w492433 4

private lemma w725869 (τ : ℍ) :
    ‖w949631 τ‖ = ‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖ := by
  rw [w949631, norm_div, norm_pow]

private lemma w057880 (τ : ℍ) (hτ : 1 / 2 ≤ τ.im) :
    ‖w949631 τ‖ ≤ Real.exp (2 * π * τ.im + 100) := by
  set e := Real.exp (2 * π * τ.im) with he
  have he0 : 0 < e := Real.exp_pos _
  have hinv : Real.exp (-2 * π * τ.im) = e⁻¹ := by
    rw [he, ← Real.exp_neg]; ring_nf
  have hD := w552559 τ hτ
  rw [hinv] at hD
  have hE := w233091 τ hτ
  have w303042 : ‖ModularForm.E₄ τ‖ ^ 3 ≤ 30 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hE 3
  have hpos : 0 < e⁻¹ / 4 := by positivity
  rw [w725869, Real.exp_add, ← he]
  calc ‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖
      ≤ ‖ModularForm.E₄ τ‖ ^ 3 / (e⁻¹ / 4) :=
        div_le_div_of_nonneg_left (by positivity) hpos hD
    _ ≤ 30 ^ 3 / (e⁻¹ / 4) := div_le_div_of_nonneg_right w303042 hpos.le
    _ = 108000 * e := by field_simp; norm_num
    _ ≤ Real.exp 100 * e := mul_le_mul_of_nonneg_right w440117 he0.le
    _ = e * Real.exp 100 := mul_comm _ _

private lemma w677237 (τ : ℍ) (hτ : 2 ≤ τ.im) :
    Real.exp (2 * π * τ.im - 100) ≤ ‖w949631 τ‖ := by
  have hτ' : 1 / 2 ≤ τ.im := by linarith
  set e := Real.exp (2 * π * τ.im) with he
  have he0 : 0 < e := Real.exp_pos _
  have hinv : Real.exp (-2 * π * τ.im) = e⁻¹ := by
    rw [he, ← Real.exp_neg]; ring_nf
  have hD := w496973 τ hτ'
  rw [hinv] at hD
  have w348293 : 0 < ‖ModularForm.discriminant τ‖ := by
    have := w552559 τ hτ'
    exact lt_of_lt_of_le (by positivity) this
  have hE : 1 / 2 ≤ ‖ModularForm.E₄ τ‖ := by
    have h1 := w151733 τ hτ
    have h2 := norm_sub_norm_le (1 : ℂ) (ModularForm.E₄ τ)
    rw [norm_sub_rev] at h2
    simp only [norm_one] at h2
    linarith
  have w303042 : (1 / 2 : ℝ) ^ 3 ≤ ‖ModularForm.E₄ τ‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hE 3
  have w715732 : (32 : ℝ) ≤ Real.exp 100 := le_trans (by norm_num) w440117
  rw [w725869, Real.exp_sub, ← he]
  calc e / Real.exp 100 ≤ e / 32 := div_le_div_of_nonneg_left he0.le (by norm_num) w715732
    _ = (1 / 2) ^ 3 / (4 * e⁻¹) := by field_simp; norm_num
    _ ≤ ‖ModularForm.E₄ τ‖ ^ 3 / (4 * e⁻¹) := div_le_div_of_nonneg_right w303042 (by positivity)
    _ ≤ ‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖ :=
        div_le_div_of_nonneg_left (by positivity) w348293 hD

theorem w595247 : w303052 := by
  intro τ hτ
  have hy := w920583 hτ
  have hpi := Real.pi_pos
  have w889066 := Real.pi_le_four
  have hnn : 0 ≤ log⁺ ‖w949631 τ‖ := Real.posLog_nonneg
  rw [abs_le]
  constructor
  ·
    rcases lt_or_ge τ.im 2 with h2 | h2
    · nlinarith
    · have w800715 := w677237 τ h2
      have w569242 : 0 < ‖w949631 τ‖ := lt_of_lt_of_le (Real.exp_pos _) w800715
      have w463900 : 2 * π * τ.im - 100 ≤ Real.log ‖w949631 τ‖ := by
        rw [← Real.log_exp (2 * π * τ.im - 100)]
        exact Real.log_le_log (Real.exp_pos _) w800715
      have : Real.log ‖w949631 τ‖ ≤ log⁺ ‖w949631 τ‖ := by
        rw [Real.posLog_apply]; exact le_max_right _ _
      linarith
  ·
    have w974735 := w057880 τ hy
    have w463900 : Real.log ‖w949631 τ‖ ≤ 2 * π * τ.im + 100 := by
      rcases (norm_nonneg (w949631 τ)).eq_or_lt with h0 | h0
      · rw [← h0, Real.log_zero]; nlinarith
      · rw [← Real.log_exp (2 * π * τ.im + 100)]
        exact Real.log_le_log h0 w974735
    have : log⁺ ‖w949631 τ‖ ≤ 2 * π * τ.im + 100 := by
      rw [Real.posLog_apply]
      exact max_le (by nlinarith) w463900
    linarith

end w387988
