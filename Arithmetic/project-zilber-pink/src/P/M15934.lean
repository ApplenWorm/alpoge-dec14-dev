import Mathlib
import P.M33870
import P.M62015
import P.M01456
import P.M67446
import P.M73018
import P.M58424
import P.M59284
import P.M67717

namespace v648205
namespace w122608

open Complex

private lemma w510239 (m a b : ℕ) (Q : ℝ) (c : ℕ → ℂ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ ((a + b : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt n)
    (α : ℝ) (hα : 1 / 2 < α) :
    (Core.w736482 m a b Q ((1 / 2 + α : ℝ) : ℂ) - LSeries c ((1 / 2 + α : ℝ) : ℂ)).re ≤
      Real.log Q / 2 + (m : ℝ) * (1 / (α + 1 / 2) + 1 / (α - 1 / 2)) +
        ((a + b : ℕ) : ℝ) * (Real.log ((α + 3 / 2) / (2 * Real.pi)) / 2 + w618128 (1 / 2 + α)) := by
  have hσ1 : 1 < 1 / 2 + α := by linarith
  have w732630 : 0 < 1 / 2 + α := by linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  have h1 : ((m : ℂ) * (1 / ((1 / 2 + α : ℝ) : ℂ) + 1 / (((1 / 2 + α : ℝ) : ℂ) - 1))).re =
      (m : ℝ) * (1 / (α + 1 / 2) + 1 / (α - 1 / 2)) := by
    have e : (m : ℂ) * (1 / ((1 / 2 + α : ℝ) : ℂ) + 1 / (((1 / 2 + α : ℝ) : ℂ) - 1)) =
        (((m : ℝ) * (1 / (α + 1 / 2) + 1 / (α - 1 / 2)) : ℝ) : ℂ) := by
      push_cast
      ring_nf
    rw [e, Complex.ofReal_re]
  have h2 : ((Real.log Q : ℂ) / 2).re = Real.log Q / 2 := by
    have e : (Real.log Q : ℂ) / 2 = ((Real.log Q / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.ofReal_re]
  have w463900 : Real.log ((1 / 2 + α) / (2 * Real.pi)) ≤ Real.log ((α + 3 / 2) / (2 * Real.pi)) :=
    Real.log_le_log (div_pos w732630 hpi) (div_le_div_of_nonneg_right (by linarith) hpi.le)
  have h3 : ((a : ℂ) * logDeriv Gammaℝ ((1 / 2 + α : ℝ) : ℂ)).re ≤
      (a : ℝ) * (Real.log ((α + 3 / 2) / (2 * Real.pi)) / 2) := by
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have := w961594 (1 / 2 + α) w732630
    linarith
  have h4 : ((b : ℂ) * logDeriv Gammaℝ (((1 / 2 + α : ℝ) : ℂ) + 1)).re ≤
      (b : ℝ) * (Real.log ((α + 3 / 2) / (2 * Real.pi)) / 2) := by
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have e : ((1 / 2 + α : ℝ) : ℂ) + 1 = ((α + 3 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    exact w961594 (α + 3 / 2) (by linarith)
  have h5 : -(LSeries c ((1 / 2 + α : ℝ) : ℂ)).re ≤ ((a + b : ℕ) : ℝ) * w618128 (1 / 2 + α) :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (w012403 c _ hc _ hσ1))
  unfold Core.w736482
  rw [Complex.sub_re, Complex.add_re, Complex.add_re, Complex.add_re, h1, h2]
  simp only [Nat.cast_add] at h5 ⊢
  linarith [h3, h4, h5]

theorem w608261 {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, Core.w923874 (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : Core.v783835 (fun s => ∏ j ∈ S, F j s)) (α : ℝ) (hα : 1 / 2 < α) :
    ∑ j ∈ S, Core.w591037 (F j) (fun ρ => α / (α ^ 2 + ρ.im ^ 2)) ≤
      (∑ j ∈ S, Real.log (Q j)) / 2 +
        (∑ j ∈ S, (m j : ℝ)) * (1 / (α + 1 / 2) + 1 / (α - 1 / 2)) +
        (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) *
          (Real.log ((α + 3 / 2) / (2 * Real.pi)) / 2 + w618128 (1 / 2 + α)) := by
  have key := Core.w525628 S F c m a b Q hF hsym (1 / 2 + α) 0 (by linarith)
  have e1 : ∀ j, Core.w591037 (F j) (fun ρ => α / (α ^ 2 + ρ.im ^ 2)) =
      Core.w591037 (F j) (fun ρ => ((1 / 2 + α) - 1 / 2) / (((1 / 2 + α) - 1 / 2) ^ 2 +
        (ρ.im - 0) ^ 2)) := by
    intro j
    congr 1
    funext ρ
    rw [add_sub_cancel_left, sub_zero]
  have e2 : ((1 / 2 + α : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = ((1 / 2 + α : ℝ) : ℂ) := by simp
  rw [Finset.sum_congr rfl (fun j _ => e1 j), key, e2]
  calc _ ≤ ∑ j ∈ S, (Real.log (Q j) / 2 + (m j : ℝ) * (1 / (α + 1 / 2) + 1 / (α - 1 / 2)) +
        ((a j + b j : ℕ) : ℝ) * (Real.log ((α + 3 / 2) / (2 * Real.pi)) / 2 +
          w618128 (1 / 2 + α))) :=
        Finset.sum_le_sum (fun j hj => w510239 (m j) (a j) (b j) (Q j) (c j)
          (hF j hj).2.2.2.2.1 α hα)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul,
        Finset.sum_mul]

end w122608
end v648205
