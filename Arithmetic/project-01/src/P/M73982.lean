import P.M74246
import P.M66878
import P.M78848

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400

theorem w579615 {t lam P R : ℝ} {b : ℕ} (hb : 20 ≤ b) (hP : 1 ≤ P) (ht : 8 * P ≤ t)
    (w605702 : t ^ b ≤ lam) (hR : R ≤ t ^ (b + 16)) (w221876 : 0 ≤ R) : 2 + √(12 * R + 8) ≤ lam / P := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 20 := ⟨b - 20, by omega⟩
  have w038255 : 1 ≤ t := by linarith
  have hP0 : 0 < P := by linarith
  have w857782 : 1 ≤ t ^ (c + 20 + 16) := one_le_pow₀ w038255
  have hsq : t ^ (c + 20 + 16) * t ^ 4 ≤ t ^ (c + 20) * t ^ (c + 20) := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ w038255 (by omega)
  have w008945 : 64 * P ^ 2 ≤ t ^ 2 := by nlinarith
  have h4 : 80 * P ^ 2 ≤ t ^ 4 := by
    have e : t ^ 4 = t ^ 2 * t ^ 2 := by ring
    have : 64 ≤ t ^ 2 := by nlinarith
    nlinarith
  have w311639 : 0 ≤ t ^ (c + 20) := by positivity
  have w619423 : (12 * R + 8) * (P * 2) ^ 2 ≤ lam ^ 2 := by
    have h1 : 12 * R + 8 ≤ 20 * t ^ (c + 20 + 16) := by linarith
    have h2 : (12 * R + 8) * (4 * P ^ 2) ≤ 20 * t ^ (c + 20 + 16) * (4 * P ^ 2) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : 80 * P ^ 2 * t ^ (c + 20 + 16) ≤ t ^ 4 * t ^ (c + 20 + 16) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    have h5 : t ^ (c + 20) * t ^ (c + 20) ≤ lam * lam := mul_le_mul w605702 w605702 w311639 (w311639.trans w605702)
    nlinarith
  have hs : √(12 * R + 8) ≤ lam / P / 2 := by
    refine Real.sqrt_le_iff.2 ⟨by have := w311639.trans w605702; positivity, ?_⟩
    rw [div_div, div_pow, le_div_iff₀ (by positivity)]
    exact w619423
  have hl : 2 ≤ lam / P / 2 := by
    rw [div_div, le_div_iff₀ (by positivity)]
    have : t ≤ t ^ (c + 20) := le_self_pow₀ w038255 (by omega)
    linarith
  have e : lam / P = lam / P / 2 + lam / P / 2 := by ring
  linarith

theorem w674176 {lam P n k : ℝ} (hP : 0 < P) (hk : 0 < k) (hn : 0 ≤ n)
    (hnk : n * (4 * P ^ 2) ≤ k) (w605702 : 2 * P ≤ lam) : 1 + lam * √(n / k) ≤ lam / P := by
  have hs : √(n / k) ≤ 1 / (2 * P) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, div_le_div_iff₀ hk (by positivity)]
    nlinarith
  have w740422 : 0 ≤ lam := by linarith
  have h1 : lam * √(n / k) ≤ lam * (1 / (2 * P)) := mul_le_mul_of_nonneg_left hs w740422
  have h2 : 1 ≤ lam * (1 / (2 * P)) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
  have e : lam / P = lam * (1 / (2 * P)) + lam * (1 / (2 * P)) := by field_simp; ring
  linarith

theorem w414485 {m X k R τ e : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hX : X / k ≤ R) (hR : 0 ≤ R)
    (w551961 : 0 ≤ τ) (hτ : τ ≤ 1) (he : 2 + √(12 * R + 8) ≤ e) :
    2 * m + √(m ^ 2 * (8 * (X / k) + 4) + 4 * m * (R + 1) * τ / k) ≤ m * e := by
  have hm0 : 0 ≤ m := by linarith
  have hA : 0 ≤ 4 * m * (R + 1) := mul_nonneg (by linarith) (by linarith)
  have h1 : 4 * m * (R + 1) * τ / k ≤ 4 * m ^ 2 * (R + 1) := by
    rw [div_le_iff₀ (by linarith)]
    have a1 : 4 * m * (R + 1) * τ ≤ 4 * m * (R + 1) * 1 := mul_le_mul_of_nonneg_left hτ hA
    have a2 : 4 * m * (R + 1) * 1 ≤ 4 * m * (R + 1) * m := mul_le_mul_of_nonneg_left hm hA
    have a3 : 0 ≤ 4 * m ^ 2 * (R + 1) := by nlinarith
    have w560602 : 4 * m ^ 2 * (R + 1) * 1 ≤ 4 * m ^ 2 * (R + 1) * k := mul_le_mul_of_nonneg_left hk a3
    nlinarith
  have h2 : m ^ 2 * (8 * (X / k) + 4) ≤ m ^ 2 * (8 * R + 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg m)
  have w660186 : m ^ 2 * (8 * (X / k) + 4) + 4 * m * (R + 1) * τ / k ≤ (m * √(12 * R + 8)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
  have hsq := Real.sqrt_le_iff.2 ⟨mul_nonneg hm0 (Real.sqrt_nonneg _), w660186⟩
  calc 2 * m + √(m ^ 2 * (8 * (X / k) + 4) + 4 * m * (R + 1) * τ / k)
      ≤ m * (2 + √(12 * R + 8)) := by nlinarith
    _ ≤ m * e := mul_le_mul_of_nonneg_left he hm0

theorem w734379 {t J H x : ℝ} (ht : 4000 ≤ t) (w513829 : 1 ≤ J) (w354342 : Real.exp (-t) ≤ J⁻¹)
    (hH : H ≤ t) (hx : x ≤ -t ^ 2) : H * Real.exp x ≤ J ^ (-1 / 2 : ℝ) := by
  have h1 : H * Real.exp x ≤ Real.exp t * Real.exp (-t ^ 2) :=
    mul_le_mul (hH.trans (by linarith [Real.add_one_le_exp t])) (Real.exp_le_exp.2 hx)
      (Real.exp_nonneg _) (Real.exp_nonneg _)
  have h2 : Real.exp t * Real.exp (-t ^ 2) ≤ Real.exp (-t) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have h3 : J⁻¹ ≤ J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le w513829 (by norm_num)
  linarith

theorem w241281 {u : ℕ} {J : ℝ} (w513829 : 1 ≤ J) (hu : (u : ℝ) ≤ Real.exp J) :
    ht ((u : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := by
  have h1 : ht ((u : ℤ), 1) ≤ J := by
    unfold ht
    simp only [Int.natAbs_natCast, Int.natAbs_one, Nat.cast_max, Nat.cast_one]
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_right _ _))]
    exact max_le hu (Real.one_le_exp (by linarith))
  calc ht ((u : ℤ), 1) ≤ J := h1
    _ = J ^ (1 : ℝ) := (Real.rpow_one J).symm
    _ ≤ J ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le w513829 (by norm_num)

end w439130.E.w816080
