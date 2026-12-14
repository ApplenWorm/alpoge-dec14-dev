module
public import P.M22568

@[expose] public section

namespace w387988

open w351061 Real

def w852029 (a b : ℤ) : WeierstrassCurve ℤ :=
  { a₁ := 0, a₂ := b - a, a₃ := 0, a₄ := -(a * b), a₆ := 0 }

def w086880 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ w588313 W ∧
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        W.baseChange ℚ = C • (w852029 a b).baseChange ℚ) ∧
      (c : ℤ) ^ 2 ≤ 2 * |W.c₄| ∧ w445573 W ≤ 4 * w856042 (a * b * c)

def w202785 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧ w588313 W ∧
      (∃ C' : WeierstrassCurve.VariableChange ℚ,
        W.baseChange ℚ = C' • (w852029 a b).baseChange ℚ) ∧
      w445573 W ≤ 4 * w856042 (a * b * c) ∧
      log c ≤ (2 + η) * w217776 W + C

def w561565 : Prop := w086880 → w001507 → w527907 → w202785

def w304838 : Prop := w202785 → w692505 → w705132

end w387988
