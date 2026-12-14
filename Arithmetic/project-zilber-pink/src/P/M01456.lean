import Mathlib
import P.M33870
import P.M62015

namespace v648205
namespace Core

open Complex

noncomputable def w736482 (m a b : ℕ) (Q : ℝ) (s : ℂ) : ℂ :=
  (m : ℂ) * (1 / s + 1 / (s - 1)) + (Real.log Q : ℂ) / 2 + (a : ℂ) * logDeriv Gammaℝ s +
    (b : ℂ) * logDeriv Gammaℝ (s + 1)

def w923874 (F : ℂ → ℂ) (c : ℕ → ℂ) (m a b : ℕ) (Q : ℝ) : Prop :=
  Differentiable ℂ F ∧
  (∃ C : ℝ, ∀ s : ℂ, ‖F s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) ∧
  (∀ s : ℂ, F s = 0 → s.re = 1 / 2) ∧
  1 ≤ Q ∧
  (∀ n : ℕ, ‖c n‖ ≤ ((a + b : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt n) ∧
  ∀ s : ℂ, 1 < s.re → logDeriv F s = w736482 m a b Q s - LSeries c s

def v783835 (P : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, ‖P (1 - (starRingEnd ℂ) s)‖ = ‖P s‖

end Core
end v648205
