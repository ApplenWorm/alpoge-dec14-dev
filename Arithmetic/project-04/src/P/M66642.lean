import Mathlib
import P.M28223

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392

noncomputable section

def w063649 : ℝ := 10 ^ 1800

def w602400 : ℝ := 180

def w027670 : Prop := w827482 w063649 w602400

def w543592 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → w386165 A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      ¬ w203433 W → w434398 W N →
        (N : ℝ) ≤ 6 * w063649 ^ 2 * (2 * w602400 * (w176945 A B (Module.finrank ℚ K) : ℝ) ^ (w456038 + 2)) ^ (2 * w602400)

theorem w243173 (hA : w852176) (hIE : w027670) : w543592 := by
  intro A B hA1 hU K _ _ W _ N w672386 hs
  exact hA A B w063649 w602400 hA1 hU (by unfold w063649; exact one_le_pow₀ (by norm_num)) (by unfold w602400; norm_num) hIE K W N w672386 hs

end

end w733392
