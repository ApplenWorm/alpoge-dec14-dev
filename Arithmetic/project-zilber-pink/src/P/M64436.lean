import Mathlib
import P.M33870
import P.M20871
import P.M58045
import P.M64010
import P.M24093
import P.M13335
import P.M68835
import P.M20614

namespace v648205

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace w043154

variable {K : Type*} [Field K] [NumberField K]

private theorem w155749 (d : ℝ) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ d * ArithmeticFunction.vonMangoldt n) (s : ℂ) (n : ℕ) :
    ‖LSeries.term f s n‖ ≤ d * ‖LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ := by
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs with hn
  · simp
  · rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, mul_div_assoc']
    exact div_le_div_of_nonneg_right (hf n) (by positivity)

private theorem w015034 (d : ℝ) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ d * ArithmeticFunction.vonMangoldt n) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n ↦ ‖LSeries.term f s n‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (w155749 d f hf s)
    ((ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm.mul_left d)

private theorem w781642 (d : ℝ) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ d * ArithmeticFunction.vonMangoldt n) (s : ℂ) (hs : 1 < s.re) :
    ‖LSeries f s‖ ≤ d * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
  have h1 := w015034 d f hf s hs
  have h2 := (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm
  calc ‖LSeries f s‖ ≤ ∑' n, ‖LSeries.term f s n‖ := by
        unfold LSeries; exact norm_tsum_le_tsum_norm h1
    _ ≤ ∑' n, d * ‖LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ :=
        Summable.tsum_le_tsum (w155749 d f hf s) h1 (h2.mul_left d)
    _ = d * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
        rw [tsum_mul_left]
        congr 1
        refine tsum_congr fun n ↦ ?_
        rw [LSeries.norm_term_eq]
        split_ifs with hn
        · simp [hn]
        · rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

private theorem w868182 (c : w043154 K) (n : ℕ) :
    ‖c.v471415 n‖ ≤ Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n :=
  (c.w651271 n).trans (v481545.w485372 n)

theorem w315403 (c : w043154 K) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable c.v471415 s := by
  unfold LSeriesSummable
  exact Summable.of_norm
    (w015034 _ _ (w868182 c) s hs)

theorem w619656 (c : w043154 K) {s : ℂ} (hs : 1 < s.re) :
    c.w040367 s = exp (LSeries (fun n ↦ c.v471415 n / (Real.log n : ℂ)) s) := by
  exact (v481545.w623977 c.v672740 (fun s hs ↦ c.w256251 hs)
    (fun s hs ↦ c.w315403 hs) c.w548674 hs).1

theorem w638810 (c : w043154 K) {s : ℂ} (hs : 1 < s.re) : c.w040367 s ≠ 0 := by
  rw [w619656 c hs]
  exact Complex.exp_ne_zero _

theorem w213819 (c : w043154 K) {s : ℂ} (hs : 1 < s.re) :
    -deriv c.w040367 s / c.w040367 s = LSeries c.v471415 s := by
  exact (v481545.w623977 c.v672740 (fun s hs ↦ c.w256251 hs)
    (fun s hs ↦ c.w315403 hs) c.w548674 hs).2

theorem w490336 (c : w043154 K) {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ c.w040367 s := by
  have h : LSeries.abscissaOfAbsConv c.coeff < (s.re : EReal) :=
    lt_of_le_of_lt c.v816366 (by exact_mod_cast hs)
  exact (LSeries_hasDerivAt h).differentiableAt

theorem w155215 (c : w043154 K) {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries c.v471415 s‖ ≤
      Module.finrank ℚ K * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
  exact w781642 _ _ (w868182 c) s hs

end w043154

namespace v481545

variable {K : Type*} [Field K] [NumberField K]

private theorem w827481 (K : Type*) [Field K] [NumberField K] :
    dedekindZeta K = (w043154.v122109 K).w040367 :=
  funext fun s ↦ (w043154.w618041 s).symm

private theorem w314746 (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    (w253713 K n : ℂ) = (w043154.v122109 K).v471415 n :=
  (w043154.w598241 n).symm

private theorem w922838 (K : Type*) [Field K] [NumberField K] :
    (fun n ↦ (w253713 K n : ℂ)) = (w043154.v122109 K).v471415 :=
  funext (w314746 K)

theorem w661222 {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (w253713 K n : ℂ)) s := by
  rw [w922838 K]
  exact (w043154.v122109 K).w315403 hs

theorem w190263 {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = exp (LSeries (fun n ↦ (w253713 K n : ℂ) / (Real.log n : ℂ)) s) := by
  simp only [w314746 K, w827481 K]
  exact (w043154.v122109 K).w619656 hs

theorem w404835 {s : ℂ} (hs : 1 < s.re) : dedekindZeta K s ≠ 0 := by
  rw [w827481 K]
  exact (w043154.v122109 K).w638810 hs

theorem w870563 {s : ℂ} (hs : 1 < s.re) :
    -deriv (dedekindZeta K) s / dedekindZeta K s = LSeries (fun n ↦ (w253713 K n : ℂ)) s := by
  rw [w827481 K, w922838 K]
  exact (w043154.v122109 K).w213819 hs

theorem w721142 {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (dedekindZeta K) s := by
  rw [w827481 K]
  exact (w043154.v122109 K).w490336 hs

theorem w645140 {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries (fun n ↦ (w253713 K n : ℂ)) s‖ ≤
      Module.finrank ℚ K * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
  rw [w922838 K]
  exact (w043154.v122109 K).w155215 hs

end v481545

end v648205
