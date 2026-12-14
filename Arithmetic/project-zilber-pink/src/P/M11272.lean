import Mathlib
import P.M33870
import P.M62015
import P.M67446
import P.M40338
import P.M59573
import P.M21178
import P.M64313

namespace v648205
namespace Core

open Complex

theorem w476653 (x : ℝ) (n : ℕ) (hn : 2 ≤ n) (hnx : (n : ℝ) ≤ x) : w168869 x n = x - n := by
  exact v359570.w456260 x n hn hnx

theorem w815207 (x : ℝ) (hx : 2 ≤ x) (s : ℂ) (h₀ : s ≠ 0) (h₁ : s ≠ -1) :
    w262424 x s = (((x : ℂ) - 2) - ((x : ℂ) - 1) * (2 : ℂ) ^ (s + 1) + (x : ℂ) ^ (s + 1)) /
      (s * (s + 1)) := by
  exact v359570.w348371 x hx s h₀ h₁

theorem w471146 (x : ℝ) (hx : 2 ≤ x) : w262424 x 1 = ((x - 1) * (x - 2) / 2 : ℝ) := by
  exact v359570.w705556 x hx

theorem w620868 (x : ℝ) (hx : 2 ≤ x) :
    w262424 x 0 = (x * Real.log x - 2 * (x - 1) * Real.log 2 : ℝ) := by
  exact v359570.w746232 x hx

theorem w910726 (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    ‖w262424 x ρ‖ ≤ (x ^ (3 / 2 : ℝ) + 4 * x) / ‖ρ * (ρ + 1)‖ := by
  exact v359570.w023455 x hx ρ hρ

theorem w946326 (x : ℝ) (hx : 2 ≤ x) :
    ‖∑' k : ℕ, w262424 x (-(2 * (k : ℂ)))‖ ≤ x * Real.log x + 2 * x := by
  exact v359570.w863708 x hx

theorem w825004 (x : ℝ) (hx : 2 ≤ x) :
    ‖∑' k : ℕ, w262424 x (-(2 * (k : ℂ) + 1))‖ ≤ 2 * x := by
  exact v359570.w987538 x hx

end Core
end v648205
