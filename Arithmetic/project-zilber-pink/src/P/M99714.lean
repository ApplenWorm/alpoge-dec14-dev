import Mathlib
import P.M33870
import P.M62015
import P.M67446
import P.M63569
import P.M11272

namespace v648205
namespace Core
namespace v887069

open Complex

theorem w312254 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : w638497 F) (s₀ : ℂ)
    (h₀ : F s₀ ≠ 0) (f : ℂ → ℂ) (K : ℝ)
    (hf : ∀ ρ : ℂ, F ρ = 0 → ‖f ρ‖ ≤ K * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ))) :
    ‖w413046 F f‖ ≤ w591037 F (fun ρ => ‖f ρ‖) := by
  have hsum := w657000 F hF hG s₀ h₀
  have hn : Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      ‖(analyticOrderNatAt F (ρ : ℂ) : ℂ) * f ρ‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ρ => ?_)
      (hsum.mul_left (max K 0))
    rw [norm_mul, Complex.norm_natCast]
    have h1 := hf ρ ρ.2
    have hp : (0 : ℝ) ≤ (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ)) := by positivity
    have h2 : K * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ)) ≤
        max K 0 * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hp
    calc (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ‖f ρ‖
        ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (max K 0 * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg _)
      _ = max K 0 * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) := by
          ring
  unfold w413046 w591037
  refine (norm_tsum_le_tsum_norm hn).trans (le_of_eq ?_)
  congr 1
  ext ρ
  rw [norm_mul, Complex.norm_natCast]

theorem w604446 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : w638497 F) (s₀ : ℂ)
    (h₀ : F s₀ ≠ 0) (f g : ℂ → ℂ) (K : ℝ) (r : ℂ)
    (hf : ∀ ρ : ℂ, F ρ = 0 → ‖f ρ‖ ≤ K * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)))
    (hg : ∀ ρ : ℂ, F ρ = 0 → ‖g ρ‖ ≤ K * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ))) :
    (w413046 F f - w413046 F g) / r = w413046 F (fun ρ => (f ρ - g ρ) / r) := by
  unfold w413046
  have h1 := w852740 F hF hG s₀ h₀ f K hf
  have h2 := w852740 F hF hG s₀ h₀ g K hg
  rw [← h1.tsum_sub h2, ← tsum_div_const]
  congr 1
  ext ρ
  ring

theorem w404922 (y : ℝ) (hy : 2 ≤ y) (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    ‖w262424 y ρ‖ ≤ 9 * (y ^ (3 / 2 : ℝ) + 4 * y) * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) := by
  have hb := w910726 y hy ρ hρ
  have w143865 : (1 / 2 : ℝ) ≤ ‖ρ‖ := by rw [← hρ]; exact Complex.re_le_norm ρ
  have hsq : ‖ρ‖ ^ 2 ≤ ‖ρ + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
    rw [hρ]
    nlinarith
  have hm : ‖ρ‖ ≤ ‖ρ + 1‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq
  have hA : 0 ≤ y ^ (3 / 2 : ℝ) + 4 * y := by
    have : 0 ≤ y ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    linarith
  have hpos : 0 < (1 + ‖ρ‖) ^ 2 / 9 := by positivity
  have hden : (1 + ‖ρ‖) ^ 2 / 9 ≤ ‖ρ * (ρ + 1)‖ := by
    rw [norm_mul]
    nlinarith [norm_nonneg ρ]
  have h1 : (y ^ (3 / 2 : ℝ) + 4 * y) / ‖ρ * (ρ + 1)‖ ≤
      (y ^ (3 / 2 : ℝ) + 4 * y) / ((1 + ‖ρ‖) ^ 2 / 9) :=
    div_le_div_of_nonneg_left hA hpos hden
  have hbase : (1 : ℝ) ≤ 1 + ‖ρ‖ := by linarith [norm_nonneg ρ]
  have h2 : (1 + ‖ρ‖) ^ (-(2 : ℝ)) ≤ (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hbase (by norm_num)
  have h3 : (1 + ‖ρ‖) ^ (-(2 : ℝ)) = ((1 + ‖ρ‖) ^ 2)⁻¹ := by
    rw [Real.rpow_neg (by linarith), Real.rpow_two]
  have h4 : (y ^ (3 / 2 : ℝ) + 4 * y) / ((1 + ‖ρ‖) ^ 2 / 9) =
      9 * (y ^ (3 / 2 : ℝ) + 4 * y) * (1 + ‖ρ‖) ^ (-(2 : ℝ)) := by
    rw [h3]
    field_simp
  calc ‖w262424 y ρ‖ ≤ _ := hb
    _ ≤ _ := h1
    _ = _ := h4
    _ ≤ 9 * (y ^ (3 / 2 : ℝ) + 4 * y) * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)

end v887069
end Core
end v648205
