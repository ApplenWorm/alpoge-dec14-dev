module
public import P.M26041
public import P.M25206

@[expose] public section

namespace w387988

open w351061 Real

def w451118 (C : ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ (3 * C (4 * n + 5) + 14) * (12 * n + 18) ^ 2

def w559598 : Prop :=
  ∀ C : ℕ → ℕ, w892392 C → ∀ n : ℕ, w481361 (1 / ((n : ℝ) + 1)) (w451118 C n)

def w275423 : Prop := ∀ C : ℕ → ℕ, Computable C → Computable (w451118 C)

def w021046 : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 →
    w019722 W ≤ 1152 * π * w019674 W ^ (-(1 / 6 : ℝ)) * (1 + log (w019674 W / ‖W.Δ‖))

def w535327 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ w588313 W ∧
      w445573 W ≤ 4 * w856042 (a * b * c) ∧
      log c ≤ (2 + η) * w217776 W + (log 8 / 6 + (2 + η) *
        (1 / 2 * log (1152 * π) + η / (6 * (2 + η)) / 2 - 1 / 2 -
          1 / 2 * log (η / (6 * (2 + η)))))

def w223162 : Prop := w086880 → w001507 → w021046 → w535327

def w695188 : Prop := w535327 → w559598

end w387988
