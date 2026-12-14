module

public import P.M26907
public import P.M02033

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w413812

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w776678 {x : ℝ} (hx : 2 ≤ x) : (x + 1) * x ≤ x ^ 6 := by
  have h4 : (2 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
  have w911673 : x ^ 6 = x ^ 4 * x ^ 2 := by ring
  nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg x)]

theorem w155355 (β₀ A a : ℝ) (K₀ Q cH w908345 w402844 w066321 c : ℕ) (B : ℝ) : ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
      3 * Real.log w231743.sc.lo + Real.log Q + w231743.sc.n * R.w253013 * (((w231743.K + 2 : ℕ) : ℝ) + 4) ≤
        Real.log w231743.x ^ 2 := by
  refine ⟨max 2 (Real.exp (3 * |B| + Real.log K₀ + 1)), ?_⟩
  intro w231743 R hx
  have hx2 : (2 : ℝ) ≤ w231743.x := (le_max_left _ _).trans hx
  have hx0 : 0 < w231743.x := by linarith
  have hl : 3 * |B| + Real.log K₀ + 1 ≤ Real.log w231743.x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact (le_max_right _ _).trans hx
  have hK₀ : 0 ≤ Real.log (K₀ : ℝ) := Real.log_natCast_nonneg K₀
  have hB : 0 ≤ |B| := abs_nonneg B
  have w239942 : 1 ≤ Real.log w231743.x := by linarith
  have hs := w231743.w370779
  have hT : (100 : ℝ) ≤ w231743.sc.T := w231743.sc.w487912
  have hh : 1 ≤ w231743.h := by
    have : (1 : ℝ) ≤ w231743.sc.T ^ c := one_le_pow₀ (by linarith)
    linarith [hs.w712866]
  have w206306 : 1 ≤ w231743.sc.lo := by
    have : (1 : ℝ) ≤ (w231743.h * w231743.sc.T) ^ c := one_le_pow₀ (by nlinarith)
    linarith [hs.w406919]
  have hlo : Real.log w231743.sc.lo ≤ |B| * Real.log w231743.x :=
    calc Real.log w231743.sc.lo ≤ Real.log w231743.sc.Y := Real.log_le_log (by linarith) w231743.sc.w498222
      _ ≤ B * Real.log w231743.x := hs.w771002
      _ ≤ |B| * Real.log w231743.x := mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith)
  have hQ : Real.log (Q : ℝ) ≤ Real.log (K₀ : ℝ) := by
    have h5 : (5 : ℝ) ≤ Q := by exact_mod_cast R.w201351
    exact Real.log_le_log (by linarith) (by exact_mod_cast R.w423972)
  have hη : 0 < w231743.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) w231743.w835297
  have w760081 : 0 ≤ R.w253013 := div_nonneg hη.le (Nat.cast_nonneg _)
  have w365556 : R.w253013 ≤ w231743.η * (w231743.x ^ 6)⁻¹ := by
    have h := R.w020665
    rw [Real.rpow_neg hx0.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h
  have hn : (w231743.sc.n : ℝ) ≤ w231743.x + 1 := by
    rw [hs.n_eq]
    exact (Nat.ceil_lt_add_one hx0.le).le
  have w491383 : (w231743.K : ℝ) * w231743.η = Real.log w231743.x := w231743.w749008
  have w799847 : w231743.η ≤ 1 / 50 := w231743.w551512
  have w273365 : 0 < w231743.x ^ 6 := by positivity
  have w463900 : Real.log w231743.x + 1 ≤ w231743.x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have h3 : (w231743.sc.n : ℝ) * R.w253013 * (((w231743.K + 2 : ℕ) : ℝ) + 4) ≤ 1 := by
    push_cast
    have w292120 : 0 ≤ (w231743.K : ℝ) + 2 + 4 := by positivity
    have w581550 : (w231743.sc.n : ℝ) * R.w253013 ≤ (w231743.x + 1) * (w231743.η * (w231743.x ^ 6)⁻¹) :=
      mul_le_mul hn w365556 w760081 (by linarith)
    calc (w231743.sc.n : ℝ) * R.w253013 * ((w231743.K : ℝ) + 2 + 4)
        ≤ (w231743.x + 1) * (w231743.η * (w231743.x ^ 6)⁻¹) * ((w231743.K : ℝ) + 2 + 4) :=
          mul_le_mul_of_nonneg_right w581550 w292120
      _ = (w231743.x + 1) * ((w231743.K : ℝ) * w231743.η + 6 * w231743.η) * (w231743.x ^ 6)⁻¹ := by ring
      _ ≤ (w231743.x + 1) * w231743.x * (w231743.x ^ 6)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 w273365.le)
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          rw [w491383]
          linarith
      _ ≤ 1 := by
          rw [← div_eq_mul_inv]
          exact (div_le_one w273365).2 (w776678 hx2)
  have h4 : 3 * |B| * Real.log w231743.x + Real.log K₀ + 1 ≤ Real.log w231743.x ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl (by linarith : (0 : ℝ) ≤ Real.log w231743.x),
      mul_nonneg (sub_nonneg.2 w239942) (by linarith : (0 : ℝ) ≤ Real.log K₀ + 1)]
  nlinarith

end w920300.w413812
