import Mathlib
import P.M33870
import P.M62015
import P.M01456
import P.M67446
import P.M63569
import P.M47995
import P.M43129
import P.M11635
import P.M56844

namespace v648205
namespace Core

open Complex

theorem w571869 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : w638497 F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) :
    ∃ κ : ℝ, ∀ s : ℂ, F s ≠ 0 →
      (logDeriv F s).re = κ + w591037 F (fun ρ => (s.re - 1 / 2) / ‖s - ρ‖ ^ 2) := by
  exact w626129.w571869 F hF hG hz

theorem w525628 {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, w923874 (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : v783835 (fun s => ∏ j ∈ S, F j s)) (σ t : ℝ) (hσ : 1 < σ) :
    ∑ j ∈ S, w591037 (F j) (fun ρ => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (ρ.im - t) ^ 2)) =
      ∑ j ∈ S, (w736482 (m j) (a j) (b j) (Q j) ((σ : ℂ) + (t : ℂ) * I) -
        LSeries (c j) ((σ : ℂ) + (t : ℂ) * I)).re := by
  exact w626129.w525628 S F c m a b Q hF hsym σ t hσ

theorem w972488 {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, w923874 (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : v783835 (fun s => ∏ j ∈ S, F j s)) (t : ℝ) :
    ∑ j ∈ S, w591037 (F j) (fun ρ => 1 / (1 + (ρ.im - t) ^ 2)) ≤
      ∑ j ∈ S, (Real.log (Q j) + 3 * ((a j + b j + m j : ℕ) : ℝ) * (1 + Real.log (|t| + 2))) := by
  exact w626129.w972488 S F c m a b Q hF hsym t

end Core
end v648205
