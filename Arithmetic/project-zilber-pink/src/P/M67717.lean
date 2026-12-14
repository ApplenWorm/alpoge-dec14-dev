import Mathlib
import P.M33870
import P.M62015
import P.M58424
import P.M20261

namespace v648205
namespace w122608

open Complex

private lemma w378131 (σ : ℝ) (n : ℕ) :
    LSeries.term (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (σ : ℂ) n =
      ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, Complex.ofReal_div,
      Complex.ofReal_cpow (Nat.cast_nonneg n) σ]
    norm_cast

theorem w238118 (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) := by
  have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ)
  unfold LSeriesSummable at h
  have he : LSeries.term (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (σ : ℂ) =
      fun n : ℕ => ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ) :=
    funext (w378131 σ)
  rw [he] at h
  exact Complex.summable_ofReal.mp h

theorem w207201 (σ : ℝ) : 0 ≤ w618128 σ := by
  unfold w618128
  exact tsum_nonneg fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg n) σ)

theorem w237885 (σ : ℝ) (hσ : 2 ≤ σ) : w618128 σ ≤ 11 / 10 := by
  have hc : ∀ n : ℕ, ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ ≤
      1 * ArithmeticFunction.vonMangoldt n := by
    intro n
    rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, one_mul]
  have hb := Core.w318256 (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) 1 hc
    (σ : ℂ) (by simpa using hσ)
  have hL : LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (σ : ℂ) =
      ((w618128 σ : ℝ) : ℂ) := by
    unfold LSeries w618128
    rw [Complex.ofReal_tsum]
    exact tsum_congr (w378131 σ)
  rw [hL, Complex.norm_real, Real.norm_eq_abs] at hb
  have := le_abs_self (w618128 σ)
  linarith

theorem w012403 (c : ℕ → ℂ) (d : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ d * ArithmeticFunction.vonMangoldt n) (σ : ℝ) (hσ : 1 < σ) :
    ‖LSeries c (σ : ℂ)‖ ≤ d * w618128 σ := by
  have hle : ∀ n : ℕ, ‖LSeries.term c (σ : ℂ) n‖ ≤
      d * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) := by
    intro n
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte, Complex.ofReal_re]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hc n) (Real.rpow_nonneg (Nat.cast_nonneg n) σ)
  have w361782 : Summable fun n : ℕ => d * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) :=
    (w238118 σ hσ).mul_left d
  have hsn : Summable fun n : ℕ => ‖LSeries.term c (σ : ℂ) n‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hle w361782
  unfold LSeries w618128
  rw [← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hle w361782)

end w122608
end v648205
