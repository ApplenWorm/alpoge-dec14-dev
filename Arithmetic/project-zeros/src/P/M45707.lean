module

public import P.M04716

@[expose] public section

namespace w920300

theorem w509761 {x r : ℝ} (hx : 0 ≤ x) (h : x * |r| ≤ 1) :
    r - 1 ≤ Real.exp (-x) * r := by
  rcases le_or_gt 0 r with hr | hr
  · have h1 : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
    rw [abs_of_nonneg hr] at h
    have h2 := mul_le_mul_of_nonneg_right h1 hr
    linarith
  · have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 := mul_le_mul_of_nonpos_right h1 hr.le
    linarith

theorem w893701 {κ : ℝ} (hκ : 0 < κ) (A w873598 : ℝ) (hA : 0 ≤ A) : ∃ w873201 : ℝ, 0 < w873201 ∧
    ∀ (B : ℝ) (Z Z' : ENNReal), Z ≤ ENNReal.ofReal (w873598 * B ^ 2) →
      Z' ≤ 2 * ENNReal.ofReal (w873201 / 4 * B ^ 2) + 2 * ENNReal.ofReal (w873201 / 4 * B ^ 2) →
      A * (2 * √(Z.toReal * Z'.toReal) + Z'.toReal) ≤ κ / 4 * B ^ 2 := by
  set K := max w873598 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  have hsK : 0 ≤ √K := Real.sqrt_nonneg K
  set s := min 1 (κ / (4 * (A + 1) * (2 * √K + 1))) with hs
  have w533691 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have w344415 : s * (4 * (A + 1) * (2 * √K + 1)) ≤ κ := by
    have := min_le_right 1 (κ / (4 * (A + 1) * (2 * √K + 1)))
    rwa [le_div_iff₀ (by positivity)] at this
  refine ⟨s ^ 2, by positivity, fun B Z Z' w512847 hZ' => ?_⟩
  have w347809 : 0 ≤ B ^ 2 := sq_nonneg B
  have w509380 : Z.toReal ≤ K * B ^ 2 := by
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    exact w512847.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) w347809))
  have w410775 : Z'.toReal ≤ s ^ 2 * B ^ 2 := by
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    have e : (2 : ENNReal) * ENNReal.ofReal (s ^ 2 / 4 * B ^ 2) +
        2 * ENNReal.ofReal (s ^ 2 / 4 * B ^ 2) = ENNReal.ofReal (s ^ 2 * B ^ 2) := by
      have : s ^ 2 * B ^ 2 = 4 * (s ^ 2 / 4 * B ^ 2) := by ring
      rw [this, ENNReal.ofReal_mul (p := 4) (by norm_num), ENNReal.ofReal_ofNat]
      ring
    exact hZ'.trans e.le
  have w327918 : 0 ≤ Z'.toReal := ENNReal.toReal_nonneg
  have hsq : √(Z.toReal * Z'.toReal) ≤ √K * s * B ^ 2 := by
    have h1 : Z.toReal * Z'.toReal ≤ (√K * s * B ^ 2) ^ 2 := by
      have : (√K * s * B ^ 2) ^ 2 = (K * B ^ 2) * (s ^ 2 * B ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hK0]
        ring
      rw [this]
      exact mul_le_mul w509380 w410775 w327918 (by positivity)
    calc √(Z.toReal * Z'.toReal) ≤ √((√K * s * B ^ 2) ^ 2) := Real.sqrt_le_sqrt h1
      _ = √K * s * B ^ 2 := Real.sqrt_sq (by positivity)
  have h3 : A * (2 * (√K * s) + s ^ 2) ≤ κ / 4 := by
    have h4 : 0 ≤ A * s * (1 - s) := mul_nonneg (mul_nonneg hA w533691.le) (by linarith)
    have h5 : 0 ≤ √K * s := mul_nonneg hsK w533691.le
    have w911673 : A * (2 * (√K * s) + s ^ 2) ≤ (A + 1) * (s * (2 * √K + 1)) := by nlinarith
    linarith
  calc A * (2 * √(Z.toReal * Z'.toReal) + Z'.toReal) ≤
        A * (2 * (√K * s * B ^ 2) + s ^ 2 * B ^ 2) := by gcongr
    _ = A * (2 * (√K * s) + s ^ 2) * B ^ 2 := by ring
    _ ≤ κ / 4 * B ^ 2 := mul_le_mul_of_nonneg_right h3 w347809

theorem w783792 {κ : ℝ} (hκ : 0 < κ) (w873598 A C1 w153377 : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 8 ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ w744651 : ℝ, 1 ≤ w744651 ∧ ∀ T : ℝ, w744651 ≤ T → 1 ≤ 2 * ε * T ∧
      1 + 1 / (2 * Real.pi) * w873598 * (w089582 (2 * ε * T) T + 2 * ε * T) +
          A * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) +
            (1 + |C1|) * (2 * ε * T)) + w153377 * (2 * ε * T) <
        1 / (2 * Real.pi) * (3 / 4 * κ) * w089582 (2 * ε * T) T ^ 2 := by
  have hπ : 0 < Real.pi := Real.pi_pos
  set c := 1 / (2 * Real.pi) with hc
  have hc0 : 0 < c := by positivity
  set k := c * (3 / 4 * κ) with hk
  have w532320 : 0 < k := by positivity
  set w763331 := (|A| * |C1| + 3) / k + 3 with w262360
  have w623519 : 3 ≤ w763331 := by
    have : 0 ≤ (|A| * |C1| + 3) / k := by positivity
    linarith
  have w394241 : |A| * |C1| * w763331 + 3 ≤ k * w763331 ^ 2 := by
    have h1 : |A| * |C1| + 3 ≤ k * w763331 := by
      rw [w262360, mul_add, mul_div_cancel₀ _ w532320.ne']
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ w763331)
    nlinarith
  have w589637 : 5 < Real.exp w763331 := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ w763331 by linarith)
    nlinarith
  have w713276 : Real.exp w763331 - 1 ≠ 0 := by linarith
  set ε := 1 / (2 * (Real.exp w763331 - 1)) with hε
  have w880922 : 0 < ε := by
    have : 0 < Real.exp w763331 - 1 := by linarith
    positivity
  have w222114 : ε < 1 / 8 := by
    rw [hε, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have he1 : 1 + 1 / (2 * ε) = Real.exp w763331 := by
    rw [hε]
    field_simp
    ring
  have hL : Real.log (1 + 1 / (2 * ε)) = w763331 := by rw [he1, Real.log_exp]
  set δ := 1 / ((|A| + 1) * Real.exp w763331) with hδ
  have w082940 : 0 < δ := by positivity
  set M := |c * w873598| * (w763331 + 1) + |A| * (1 + |C1|) + |w153377| with hM
  have w646646 : 0 ≤ M := by positivity
  refine ⟨ε, w880922, w222114, δ, w082940, max 1 ((M + 1) / (2 * ε)), le_max_left _ _, fun T hT => ?_⟩
  have w735590 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hT)
  have hu0 : M + 1 ≤ 2 * ε * T := by
    have h := le_trans (le_max_right _ _) hT
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  refine ⟨by linarith, ?_⟩
  set u0 := 2 * ε * T with w083087
  have w000959 : T / u0 = 1 / (2 * ε) := by
    rw [w083087]
    field_simp
  have hB : w089582 u0 T = u0 * w763331 := by
    unfold w089582
    rw [w000959, hL]
  rw [hB, hL, he1]
  have w794512 : 1 ≤ u0 := by linarith
  have hde : δ * Real.exp w763331 = 1 / (|A| + 1) := by
    rw [hδ]
    field_simp
  have w849748 : A * (u0 ^ 2 * (δ * Real.exp w763331)) ≤ u0 ^ 2 := by
    rw [hde, show A * (u0 ^ 2 * (1 / (|A| + 1))) = u0 ^ 2 * (A / (|A| + 1)) by ring]
    apply mul_le_of_le_one_right (sq_nonneg _)
    rw [div_le_one (by positivity)]
    linarith [le_abs_self A]
  have hA1 : c * w873598 * (u0 * w763331 + u0) ≤ |c * w873598| * ((w763331 + 1) * u0) := by
    rw [show c * w873598 * (u0 * w763331 + u0) = c * w873598 * ((w763331 + 1) * u0) by ring]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hA2 : A * (u0 ^ 2 * (|C1| * w763331)) ≤ |A| * (u0 ^ 2 * (|C1| * w763331)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have w427030 : A * ((1 + |C1|) * u0) ≤ |A| * ((1 + |C1|) * u0) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have w848249 : w153377 * u0 ≤ |w153377| * u0 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have w053627 : (|A| * |C1| * w763331 + 3) * u0 ^ 2 ≤ k * (u0 * w763331) ^ 2 := by
    have := mul_le_mul_of_nonneg_right w394241 (sq_nonneg u0)
    nlinarith
  have hq : 1 + M * u0 < 2 * u0 ^ 2 := by
    have h5 : (M + 1) * u0 ≤ u0 * u0 := mul_le_mul_of_nonneg_right hu0 (by linarith)
    have w911673 : 1 ≤ u0 * u0 := one_le_mul_of_one_le_of_one_le w794512 w794512
    linarith
  linarith

end w920300
