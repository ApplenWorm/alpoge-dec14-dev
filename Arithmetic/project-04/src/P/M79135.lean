import Mathlib
import P.M28223
import P.M66642

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392

noncomputable section

def w491394 (D : ℕ) (A : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ D → ∀ (t : F), t ≠ 0 → t ≠ 1 →
    v818239 t ≤ A * (Module.finrank ℚ F : ℝ) ^ B * (1 + w475315 F t + w280798 F)

def w871466 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A →
    ∀ (K : Type) [Field K] [NumberField K], w491394 (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ), w434398 W N →
        N ≤ w176945 A B (Module.finrank ℚ K) ^ w456038 ∨
          v818239 W.j ≤ (w176945 A B (Module.finrank ℚ K) : ℝ) ^ w456038 * Real.log (6 * N)

def w281565 : Prop :=
  ∀ (A : ℝ) (B : ℕ) (c κ : ℝ), 1 ≤ A → 1 ≤ c → 1 ≤ κ → w827482 c κ →
    ∀ (K : Type) [Field K] [NumberField K], w491394 (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ), ¬ w203433 W → w434398 W N →
        (N : ℝ) ≤ 6 * c ^ 2 * (2 * κ * (w176945 A B (Module.finrank ℚ K) : ℝ) ^ (w456038 + 2)) ^ (2 * κ)

def w844950 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A →
    ∀ (K : Type) [Field K] [NumberField K], w491394 (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ), ¬ w203433 W → w434398 W N →
        (N : ℝ) ≤ 6 * w063649 ^ 2 * (2 * w602400 * (w176945 A B (Module.finrank ℚ K) : ℝ) ^ (w456038 + 2)) ^ (2 * w602400)

theorem w178706 {A : ℝ} {B : ℕ} (h : w386165 A B) (D : ℕ) : w491394 D A B :=
  fun F _ _ _ t h0 h1 => h F t h0 h1

theorem w943997 (h : w871466) : w361551 := by
  intro A B hA hU K _ _ W _ N hs
  exact h A B hA K (w178706 hU _) W N hs

theorem w893214 (h : w281565) : w852176 := by
  intro A B c κ hA hU hc hκ hIE K _ _ W _ N w672386 hs
  exact h A B c κ hA hc hκ hIE K (w178706 hU _) W N w672386 hs

theorem w348786 (h : w844950) : w543592 := by
  intro A B hA hU K _ _ W _ N w672386 hs
  exact h A B hA K (w178706 hU _) W N w672386 hs

end

end w733392
