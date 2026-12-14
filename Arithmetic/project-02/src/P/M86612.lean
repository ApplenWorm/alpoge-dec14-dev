import Mathlib

open scoped LaurentSeries
open Filter Topology

namespace w439130.w705092.w151119.w438592.w643926.w263397

private lemma w519338 {r : ℝ} (hr : 0 < r) (i : ℤ) : ‖(r : ℂ) ^ i‖ = r ^ i := by
  rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg hr.le]

private lemma w828774 {y : ℂ⸨X⸩}
    (hy : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → Summable fun n : ℤ => ‖y.coeff n * s ^ n‖)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) : Summable fun n : ℤ => ‖y.coeff n‖ * r ^ n := by
  have := hy (r : ℂ) (by exact_mod_cast hr.ne')
    (by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]; exact hr1)
  refine this.congr fun n => ?_
  rw [norm_mul, w519338 hr]

private lemma w713321 {w r₁ r₂ : ℝ} (h₁ : 0 < r₁) (hw₁ : r₁ ≤ w) (hw₂ : w ≤ r₂) (i : ℤ) :
    w ^ i ≤ r₁ ^ i + r₂ ^ i := by
  have hw : 0 < w := h₁.trans_le hw₁
  have h₂ : 0 < r₂ := hw.trans_le hw₂
  rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
  · simp only [zpow_natCast]
    have := pow_le_pow_left₀ hw.le hw₂ n
    have : 0 ≤ r₁ ^ n := pow_nonneg h₁.le n
    linarith
  · simp only [zpow_neg, zpow_natCast]
    have := inv_anti₀ (pow_pos h₁ n) (pow_le_pow_left₀ h₁.le hw₁ n)
    have : 0 ≤ (r₂ ^ n)⁻¹ := inv_nonneg.mpr (pow_nonneg h₂.le n)
    linarith

private lemma w695891 {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (n : ℕ) :
    (n : ℝ) * q ^ n ≤ ∑' k : ℕ, (k : ℝ) ^ 1 * q ^ k := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one 1 (r := q)
    (by rw [Real.norm_of_nonneg h0]; exact h1)
  have := hs.le_tsum n (fun j _ => by positivity)
  simpa using this

theorem w517615 {y : ℂ⸨X⸩}
    (hy : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → Summable fun n : ℤ => ‖y.coeff n * s ^ n‖)
    {s : ℂ} (hs : s ≠ 0) (hs1 : ‖s‖ < 1) :
    Summable fun n : ℤ => ‖(LaurentSeries.derivative ℂ y).coeff n * s ^ n‖ := by
  have hs' : 0 < ‖s‖ := norm_pos_iff.mpr hs
  set r₁ := ‖s‖ / 2 with hr₁
  set r₂ := (1 + ‖s‖) / 2 with hr₂
  have h₁ : 0 < r₁ := by positivity
  have h₂ : r₂ < 1 := by linarith
  have h₁s : r₁ < ‖s‖ := by linarith
  have hs₂ : ‖s‖ < r₂ := by linarith
  have hu : Summable fun i : ℤ => ‖y.coeff i‖ * (r₁ ^ i + r₂ ^ i) :=
    ((w828774 hy h₁ (by linarith)).add (w828774 hy (by linarith) h₂)).congr
      fun i => by ring
  set q := ‖s‖ / r₂ with hq
  have w190203 : 0 ≤ q := by positivity
  have w094685 : q < 1 := (div_lt_one (by linarith)).mpr hs₂
  set C := (∑' k : ℕ, (k : ℝ) ^ 1 * q ^ k) + ∑' k : ℕ, (k : ℝ) ^ 1 * (1 / 2 : ℝ) ^ k
  have w821773 : 0 ≤ ∑' k : ℕ, (k : ℝ) ^ 1 * q ^ k := tsum_nonneg fun k => by positivity
  have w221389 : 0 ≤ ∑' k : ℕ, (k : ℝ) ^ 1 * (1 / 2 : ℝ) ^ k := tsum_nonneg fun k => by positivity
  have hbound : ∀ i : ℤ, |(i : ℝ)| * ‖s‖ ^ i ≤ C * (r₁ ^ i + r₂ ^ i) := by
    intro i
    rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
    · simp only [zpow_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      have e : ‖s‖ ^ n = q ^ n * r₂ ^ n := by
        rw [hq, div_pow, div_mul_cancel₀]; exact pow_ne_zero _ (by linarith)
      have := w695891 w190203 w094685 n
      have w326280 : 0 ≤ r₁ ^ n := pow_nonneg h₁.le n
      have w653693 : 0 ≤ r₂ ^ n := pow_nonneg (by linarith) n
      calc (n : ℝ) * ‖s‖ ^ n = (n * q ^ n) * r₂ ^ n := by rw [e]; ring
        _ ≤ C * r₂ ^ n := by
          apply mul_le_mul_of_nonneg_right _ w653693; linarith
        _ ≤ C * (r₁ ^ n + r₂ ^ n) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
    · simp only [zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      have e : (‖s‖ ^ n)⁻¹ = (1 / 2 : ℝ) ^ n * (r₁ ^ n)⁻¹ := by
        rw [hr₁, div_pow, div_pow, one_pow]; field_simp
      have := w695891 (q := 1 / 2) (by norm_num) (by norm_num) n
      have w326280 : 0 ≤ (r₁ ^ n)⁻¹ := inv_nonneg.mpr (pow_nonneg h₁.le n)
      have w653693 : 0 ≤ (r₂ ^ n)⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith) n)
      calc (n : ℝ) * (‖s‖ ^ n)⁻¹ = (n * (1 / 2 : ℝ) ^ n) * (r₁ ^ n)⁻¹ := by rw [e]; ring
        _ ≤ C * (r₁ ^ n)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ w326280; linarith
        _ ≤ C * ((r₁ ^ n)⁻¹ + (r₂ ^ n)⁻¹) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
  have hg : Summable fun i : ℤ => ‖(i : ℂ) * y.coeff i * s ^ (i - 1)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) (hu.mul_left (C / ‖s‖))
    rw [norm_mul, norm_mul, norm_zpow, zpow_sub_one₀ hs'.ne', Complex.norm_intCast]
    have := hbound i
    calc |(i : ℝ)| * ‖y.coeff i‖ * (‖s‖ ^ i * ‖s‖⁻¹)
        = ‖y.coeff i‖ * (|(i : ℝ)| * ‖s‖ ^ i) / ‖s‖ := by field_simp
      _ ≤ ‖y.coeff i‖ * (C * (r₁ ^ i + r₂ ^ i)) / ‖s‖ := by
          gcongr
      _ = C / ‖s‖ * (‖y.coeff i‖ * (r₁ ^ i + r₂ ^ i)) := by ring
  refine ((Equiv.addRight (1 : ℤ)).summable_iff.mpr hg).congr fun n => ?_
  simp only [Function.comp_apply, Equiv.coe_addRight, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right, zsmul_eq_mul, add_sub_cancel_right]
  push_cast
  ring_nf

theorem v691828 {y : ℂ⸨X⸩}
    (hy : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → Summable fun n : ℤ => ‖y.coeff n * s ^ n‖)
    {s : ℂ} (hs : s ≠ 0) (hs1 : ‖s‖ < 1) :
    HasDerivAt (fun t => ∑' n : ℤ, y.coeff n * t ^ n)
      (∑' n : ℤ, (LaurentSeries.derivative ℂ y).coeff n * s ^ n) s := by
  have hs' : 0 < ‖s‖ := norm_pos_iff.mpr hs
  set r₁ := ‖s‖ / 2 with hr₁
  set r₂ := (1 + ‖s‖) / 2 with hr₂
  have h₁ : 0 < r₁ := by positivity
  have h₂ : r₂ < 1 := by linarith
  have h₁s : r₁ < ‖s‖ := by linarith
  have hs₂ : ‖s‖ < r₂ := by linarith
  set U : Set ℂ := {w | r₁ < ‖w‖ ∧ ‖w‖ < r₂} with w632162
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hsU : s ∈ U := ⟨h₁s, hs₂⟩
  have hu : Summable fun i : ℤ => ‖y.coeff i‖ * (r₁ ^ i + r₂ ^ i) :=
    ((w828774 hy h₁ (by linarith)).add (w828774 hy (by linarith) h₂)).congr
      fun i => by ring
  have w713276 : ∀ w ∈ U, w ≠ 0 := fun w hw => norm_pos_iff.mp (h₁.trans hw.1)
  have hF : ∀ i : ℤ, DifferentiableOn ℂ (fun w : ℂ => y.coeff i * w ^ i) U := fun i w hw =>
    ((differentiableAt_zpow.mpr (Or.inl (w713276 w hw))).const_mul _).differentiableWithinAt
  have hle : ∀ (i : ℤ) (w : ℂ), w ∈ U → ‖y.coeff i * w ^ i‖ ≤ ‖y.coeff i‖ * (r₁ ^ i + r₂ ^ i) :=
    fun i w hw => by
      rw [norm_mul, norm_zpow]
      exact mul_le_mul_of_nonneg_left (w713321 h₁ hw.1.le hw.2.le i) (norm_nonneg _)
  have hdiff := (Complex.differentiableOn_tsum_of_summable_norm hu hF hU hle).differentiableAt
    (hU.mem_nhds hsU)
  have hsum := Complex.hasSum_deriv_of_summable_norm hu hF hU hle hsU
  have key : (∑' n : ℤ, (LaurentSeries.derivative ℂ y).coeff n * s ^ n) =
      deriv (fun w : ℂ => ∑' i : ℤ, y.coeff i * w ^ i) s := by
    rw [← hsum.tsum_eq]
    conv_rhs => rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun n => ?_
    simp only [Equiv.coe_addRight, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff,
      Ring.choose_one_right, zsmul_eq_mul]
    rw [deriv_const_mul _ (differentiableAt_zpow.mpr (Or.inl hs)), deriv_zpow,
      add_sub_cancel_right]
    push_cast
    ring
  rw [key]
  exact hdiff.hasDerivAt

theorem w591979 {y : ℂ⸨X⸩}
    (hy : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → Summable fun n : ℤ => ‖y.coeff n * s ^ n‖)
    (k : ℤ) (hk : ∀ n < k, y.coeff n = 0) :
    Tendsto (fun s => (∑' n : ℤ, y.coeff n * s ^ n) * s ^ (-k)) (𝓝[≠] 0) (𝓝 (y.coeff k)) := by
  have hM := w828774 hy (r := 1 / 2) (by norm_num) (by norm_num)
  set M := ∑' n : ℤ, ‖y.coeff n‖ * (1 / 2 : ℝ) ^ n
  set K : ℝ := 2 * (1 / 2 : ℝ) ^ (-k) * M
  have w700477 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 / 2 →
      ‖(∑' n : ℤ, y.coeff n * s ^ n) * s ^ (-k) - y.coeff k‖ ≤ K * ‖s‖ := by
    intro s hs w344415
    have hs' : 0 < ‖s‖ := norm_pos_iff.mpr hs
    have hsum : Summable fun n : ℤ => y.coeff n * s ^ (n - k) := by
      refine Summable.of_norm (((hy s hs (by linarith)).mul_right ‖s ^ (-k)‖).congr fun n => ?_)
      rw [← norm_mul, mul_assoc, ← zpow_add₀ hs, sub_eq_add_neg]
    have e1 : (∑' n : ℤ, y.coeff n * s ^ n) * s ^ (-k) = ∑' n : ℤ, y.coeff n * s ^ (n - k) := by
      rw [← tsum_mul_right]
      refine tsum_congr fun n => ?_
      rw [mul_assoc, ← zpow_add₀ hs, sub_eq_add_neg]
    rw [e1, hsum.tsum_eq_add_tsum_ite k, sub_self, zpow_zero, mul_one, add_sub_cancel_left]
    have w220495 : ∀ n : ℤ, ‖(if n = k then (0 : ℂ) else y.coeff n * s ^ (n - k))‖ ≤
        2 * (1 / 2 : ℝ) ^ (-k) * ‖s‖ * (‖y.coeff n‖ * (1 / 2 : ℝ) ^ n) := by
      intro n
      split_ifs with h
      · rw [norm_zero]; positivity
      rcases lt_or_gt_of_ne h with hlt | hgt
      · rw [hk n hlt, zero_mul, norm_zero]; positivity
      obtain ⟨j, hj⟩ : ∃ j : ℕ, n - k = (j : ℤ) + 1 := ⟨(n - k - 1).toNat, by omega⟩
      rw [norm_mul, norm_zpow, hj, zpow_add_one₀ hs'.ne', zpow_natCast]
      have hsj : ‖s‖ ^ j ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_left₀ hs'.le w344415.le j
      have e2 : (1 / 2 : ℝ) ^ (-k) * (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ j * (1 / 2) := by
        rw [← zpow_add₀ (by norm_num), ← zpow_natCast, ← zpow_add_one₀ (by norm_num), ← hj]
        ring_nf
      calc ‖y.coeff n‖ * (‖s‖ ^ j * ‖s‖) ≤ ‖y.coeff n‖ * ((1 / 2 : ℝ) ^ j * ‖s‖) := by gcongr
        _ = 2 * ((1 / 2 : ℝ) ^ j * (1 / 2)) * ‖s‖ * ‖y.coeff n‖ := by ring
        _ = 2 * (1 / 2 : ℝ) ^ (-k) * ‖s‖ * (‖y.coeff n‖ * (1 / 2 : ℝ) ^ n) := by
          rw [← e2]; ring
    calc ‖∑' n : ℤ, (if n = k then (0 : ℂ) else y.coeff n * s ^ (n - k))‖
        ≤ ∑' n : ℤ, 2 * (1 / 2 : ℝ) ^ (-k) * ‖s‖ * (‖y.coeff n‖ * (1 / 2 : ℝ) ^ n) :=
          tsum_of_norm_bounded (hM.mul_left _).hasSum w220495
      _ = K * ‖s‖ := by rw [tsum_mul_left]; ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun s : ℂ => K * ‖s‖) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℂ => K * ‖s‖) (𝓝 0) (𝓝 (K * ‖(0 : ℂ)‖)) :=
      (continuous_const.mul continuous_norm).tendsto 0
    rw [norm_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  have hball : Metric.ball (0 : ℂ) (1 / 2) ∈ 𝓝[≠] (0 : ℂ) :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by norm_num))
  filter_upwards [hball, self_mem_nhdsWithin] with s w344415 hs0
  exact w700477 s hs0 (by simpa using w344415)

end w439130.w705092.w151119.w438592.w643926.w263397
