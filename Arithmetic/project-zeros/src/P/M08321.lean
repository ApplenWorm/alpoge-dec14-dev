module

public import P.M35235

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w953319

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem w659426 (a : ℝ) (ha : 0 ≤ a) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (h Z : ℝ) (q₀ P : ℕ), 0 < h →
    5 ≤ P → P ≤ q₀ ^ 2 → x ≤ q₀ → (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) ≤ Z →
    0 < w659629 x a P ∧ w659629 x a P ≤ 1 / 50 ∧ 2 ≤ w419642 x a ∧ 1 ≤ w084488 x a P ∧ w084488 x a P ≤ w317252 x a q₀ P ∧
      (w419642 x a : ℝ) * w659629 x a P ≤ 1 / 50 ∧ (w419642 x a : ℝ) * w084488 x a P * w659629 x a P = Real.log P ∧
      ((w419642 x a * w317252 x a q₀ P : ℕ) : ℝ) ≤ Z ∧
      Real.exp (((w419642 x a * w317252 x a q₀ P : ℕ) : ℝ) * w659629 x a P) ≤ Z ∧
      h * x ≤ w647552 h x q₀ * Real.exp (((w317252 x a q₀ P : ℝ) - w084488 x a P) * w419642 x a * w659629 x a P) ∧
      w647552 h x q₀ * Real.exp (((w317252 x a q₀ P : ℝ) - 1 - w084488 x a P) * w419642 x a * w659629 x a P) < h * x := by
  refine ⟨50, fun x hx h Z q₀ P hh w460004 w158248 hxq w512847 => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, x ^ (a + 30) = u := ⟨_, rfl⟩
  have w010893 : (50 : ℝ) ≤ u := by
    have h1 : x ^ (1 : ℝ) ≤ x ^ (a + 30) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [Real.rpow_one, hu] at h1
    linarith
  have hu2 : x ^ (2 * (a + 30)) = u ^ 2 := by
    rw [← hu, show 2 * (a + 30) = (a + 30) * ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul hx0,
      Real.rpow_natCast]
  have w265392 : x ^ (4 * (a + 30)) = u ^ 4 := by
    rw [← hu, show 4 * (a + 30) = (a + 30) * ((4 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul hx0,
      Real.rpow_natCast]
  have hq : (50 : ℝ) ≤ q₀ := le_trans hx hxq
  have w190203 : (0 : ℝ) < q₀ := by linarith
  have w895930 : (5 : ℝ) ≤ P := by exact_mod_cast w460004
  have w094430 : (0 : ℝ) < P := by linarith
  have w828439 : (P : ℝ) ≤ (q₀ : ℝ) ^ 2 := by exact_mod_cast w158248
  have w667311 := Real.log_two_gt_d9
  norm_num at w667311
  have w255637 : Real.log 2 ≤ Real.log P := Real.log_le_log (by norm_num) (by linarith)
  have hL : (0.69 : ℝ) ≤ Real.log P := by linarith
  have w862032 : Real.log P ≤ 2 * Real.log q₀ := by
    have h1 := Real.log_le_log w094430 w828439
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hQq : Real.log q₀ ≤ q₀ := by
    have := Real.log_le_sub_one_of_pos w190203
    linarith
  have hQ : (0.69 : ℝ) ≤ Real.log q₀ := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ q₀)
    linarith
  have w694113 : Real.exp (3 * Real.log q₀) = (q₀ : ℝ) ^ 3 := by
    have := Real.exp_log (pow_pos w190203 3)
    rw [Real.log_pow] at this
    simpa using this
  have w931234 : Real.exp (10 * Real.log q₀) = (q₀ : ℝ) ^ 10 := by
    have := Real.exp_log (pow_pos w190203 10)
    rw [Real.log_pow] at this
    simpa using this
  have w249065 : Real.log P * u ≤ (w084488 x a P : ℝ) := by
    rw [← hu]
    exact Nat.le_ceil _
  have hm_lt : (w084488 x a P : ℝ) < Real.log P * u + 1 := by
    rw [← hu]
    exact Nat.ceil_lt_add_one (mul_nonneg (by linarith) (Real.rpow_nonneg hx0 _))
  have hm1 : 1 ≤ w084488 x a P := by
    unfold w084488
    exact Nat.one_le_ceil_iff.2 (by rw [hu]; exact mul_pos (by linarith) (by linarith))
  have w489320 : u ^ 2 ≤ (w419642 x a : ℝ) := by
    rw [← hu2]
    exact Nat.le_ceil _
  have w358971 : (w419642 x a : ℝ) < u ^ 2 + 1 := by
    rw [← hu2]
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg hx0 _)
  have hN2 : 2 ≤ w419642 x a := by
    have h1 : (1 : ℝ) < x ^ (2 * (a + 30)) := by rw [hu2]; nlinarith
    unfold w419642
    have h2 := (Nat.lt_ceil (n := 1)).2 (by exact_mod_cast h1)
    omega
  have w113729 : w659629 x a P = Real.log P / ((w419642 x a : ℝ) * w084488 x a P) := rfl
  have hbase : w647552 h x q₀ = h * x / (q₀ : ℝ) ^ 3 := rfl
  have hK : w317252 x a q₀ P =
      w084488 x a P + ⌈3 * (w084488 x a P : ℝ) * Real.log q₀ / Real.log P⌉₊ := rfl
  rw [w113729, hbase, hK]
  generalize w419642 x a = N at w489320 w358971 hN2 ⊢
  generalize w084488 x a P = m at w249065 hm_lt hm1 ⊢
  generalize Real.log (P : ℝ) = w794754 at *
  generalize Real.log (q₀ : ℝ) = Q at *
  have w271105 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have w670618 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have w595136 : (0 : ℝ) < N := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have w262360 : 0 < w794754 := by linarith
  obtain ⟨y, w198322⟩ : ∃ y : ℝ, y = 3 * (m : ℝ) * Q / w794754 := ⟨_, rfl⟩
  rw [← w198322]
  have hy0 : 0 ≤ y := by
    rw [w198322]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm0.le) (by linarith)) w262360.le
  have w924030 : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
  have w605051 : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0
  generalize ⌈y⌉₊ = c at w924030 w605051 ⊢
  have hs0 : 0 < w794754 / m := div_pos w262360 hm0
  have w336925 : y * (w794754 / m) = 3 * Q := by
    rw [w198322, div_mul_div_comm, div_eq_iff (mul_ne_zero w262360.ne' hm0.ne')]
    ring
  have hs : w794754 / m ≤ 1 / 50 := by
    rw [div_le_iff₀ hm0]
    linarith [mul_le_mul_of_nonneg_left w010893 w262360.le]
  have w727708 : (N : ℝ) * (w794754 / (N * m)) = w794754 / m := by
    field_simp
  have w567923 : 3 * Q ≤ (c : ℝ) * (w794754 / m) := by
    rw [← w336925]
    exact mul_le_mul_of_nonneg_right w924030 hs0.le
  have hcs : (c : ℝ) * (w794754 / m) ≤ 3 * Q + w794754 / m := by
    have h1 := mul_le_mul_of_nonneg_right w605051.le hs0.le
    rw [add_mul, w336925, one_mul] at h1
    exact h1
  have hc1 : ((c : ℝ) - 1) * (w794754 / m) < 3 * Q := by
    rw [← w336925]
    exact mul_lt_mul_of_pos_right (by linarith) hs0
  have w024259 : (1 : ℝ) ≤ u ^ 4 := one_le_pow₀ (by linarith)
  have hZ' : (q₀ : ℝ) ^ 10 * u ^ 4 ≤ Z := by rw [← w265392]; exact w512847
  have w968117 : 0 < h * x / (q₀ : ℝ) ^ 3 := div_pos (mul_pos hh (by linarith)) (by positivity)
  refine ⟨div_pos w262360 (mul_pos w595136 hm0), ?_, hN2, hm1, Nat.le_add_right _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (mul_pos w595136 hm0)]
    linarith [mul_le_mul_of_nonneg_left w010893 w262360.le, mul_le_mul_of_nonneg_right w271105 hm0.le]
  · rw [w727708]
    exact hs
  · field_simp
  · simp only [Nat.cast_add, Nat.cast_mul]
    have w426069 : (1 : ℝ) ≤ u ^ 2 := one_le_pow₀ (by linarith)
    have w285842 : (N : ℝ) ≤ 2 * u ^ 2 := by linarith
    have w396826 : 1 ≤ (q₀ : ℝ) * u := by
      have := mul_le_mul hq w010893 (by norm_num) (by linarith)
      linarith
    have hmb : (m : ℝ) ≤ 3 * q₀ * u := by
      have h1 : w794754 * u ≤ 2 * q₀ * u := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have hyb : y ≤ 5 * m * q₀ := by
      rw [w198322, div_le_iff₀ w262360]
      have h1 : 3 * (m : ℝ) * Q ≤ 3 * m * q₀ := mul_le_mul_of_nonneg_left hQq (by linarith)
      have h2 : 0 ≤ (m : ℝ) * q₀ := by positivity
      linarith [mul_le_mul_of_nonneg_left (by linarith : (3 : ℝ) ≤ 5 * w794754) h2]
    have w701101 : (q₀ : ℝ) * u ≤ (q₀ : ℝ) ^ 2 * u := by
      have h1 : (q₀ : ℝ) ≤ (q₀ : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 (by linarith)
    have h5 : 5 * q₀ * (m : ℝ) ≤ 5 * q₀ * (3 * q₀ * u) :=
      mul_le_mul_of_nonneg_left hmb (by positivity)
    have hsum : (m : ℝ) + c ≤ 19 * (q₀ : ℝ) ^ 2 * u := by linarith
    have h3 : (N : ℝ) * (m + c) ≤ (2 * u ^ 2) * (19 * (q₀ : ℝ) ^ 2 * u) :=
      mul_le_mul w285842 hsum (by positivity) (by positivity)
    have h4 : 0 ≤ (q₀ : ℝ) ^ 2 * u ^ 3 := by positivity
    have w911673 := mul_le_mul_of_nonneg_left (by linarith : (38 : ℝ) ≤ u) h4
    have h7 : (q₀ : ℝ) ^ 2 * u ^ 4 ≤ (q₀ : ℝ) ^ 10 * u ^ 4 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) (by positivity)
    linarith
  · simp only [Nat.cast_add, Nat.cast_mul]
    have ex : (N : ℝ) * (m + c) * (w794754 / (N * m)) = w794754 + c * (w794754 / m) := by
      field_simp
    rw [ex]
    calc Real.exp (w794754 + c * (w794754 / m)) ≤ Real.exp (10 * Q) := Real.exp_le_exp.2 (by linarith)
      _ = (q₀ : ℝ) ^ 10 := w931234
      _ ≤ (q₀ : ℝ) ^ 10 * u ^ 4 := le_mul_of_one_le_right (by positivity) w024259
      _ ≤ Z := hZ'
  · simp only [Nat.cast_add]
    have ex : ((m : ℝ) + c - m) * N * (w794754 / (N * m)) = c * (w794754 / m) := by
      field_simp
      ring
    rw [ex]
    calc h * x = h * x / (q₀ : ℝ) ^ 3 * (q₀ : ℝ) ^ 3 := by field_simp
      _ ≤ h * x / (q₀ : ℝ) ^ 3 * Real.exp (c * (w794754 / m)) :=
        mul_le_mul_of_nonneg_left (by rw [← w694113]; exact Real.exp_le_exp.2 w567923) w968117.le
  · simp only [Nat.cast_add]
    have ex : ((m : ℝ) + c - 1 - m) * N * (w794754 / (N * m)) = (c - 1) * (w794754 / m) := by
      field_simp
      ring
    rw [ex]
    calc h * x / (q₀ : ℝ) ^ 3 * Real.exp ((c - 1) * (w794754 / m)) < h * x / (q₀ : ℝ) ^ 3 * (q₀ : ℝ) ^ 3 :=
        mul_lt_mul_of_pos_left (by rw [← w694113]; exact Real.exp_lt_exp.2 hc1) w968117
      _ = h * x := by field_simp

theorem w318857 {lo : ℝ} (hlo : 1 ≤ lo) {P : ℕ} (hP : 2 ≤ P) :
    lo ^ 2 ≤ (P : ℝ) ^ w970537 lo P ∧ (P : ℝ) ^ w970537 lo P ≤ P * lo ^ 2 := by
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have w094430 : (0 : ℝ) < P := by linarith
  have hL : 0 < Real.log P := Real.log_pos (by linarith)
  have w384177 : 0 < lo ^ 2 := by positivity
  have w573381 : Real.log (lo ^ 2) / Real.log P ≤ (w970537 lo P : ℝ) := Nat.le_ceil _
  have hv' : (w970537 lo P : ℝ) < Real.log (lo ^ 2) / Real.log P + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by nlinarith)) hL.le)
  have w462571 : Real.log ((P : ℝ) ^ w970537 lo P) = (w970537 lo P : ℝ) * Real.log P := Real.log_pow _ _
  constructor
  · rw [← Real.log_le_log_iff w384177 (by positivity), w462571]
    exact (div_le_iff₀ hL).1 w573381
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), w462571, Real.log_mul w094430.ne' w384177.ne']
    have h1 := mul_lt_mul_of_pos_right hv' hL
    rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at h1
    linarith

end w920300.w953319
