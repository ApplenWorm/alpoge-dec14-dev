module
public import P.M38405

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual.Lift
open Module Polynomial IntermediateField
open scoped NNReal

def w831682 : Prop := w539432 fun E F _ _ _ _ _ _ => ∀ (l : ℕ) (σ : F ≃ₐ[E] F), l.Prime →
  finrank E F = l → σ ≠ 1 → ∃ (ζ : w687479) (z : F), IsPrimitiveRoot ζ l ∧ z ≠ 0 ∧
    σ z = algebraMap w687479 F ζ * z ∧ z ^ l ∈ Set.range (algebraMap E F) ∧ E⟮z⟯ = ⊤

def w041487 : Prop := w135282 → w340221 → w061316 → w727714 → w815477 → w703637 → w965863 →
  w539432 fun E F _ _ _ _ _ _ => ∀ (s : w267866) (g : ℕ) (v : Valuation E ℝ≥0) (T x : Fin g → E) (φ ψ f u : E)
    (σ : F ≃ₐ[E] F) (z : F) (ζ c : w687479), finrank E F = s.p → w167902 s v T →
    v489398 w687479 φ x = v489398 w687479 ψ T → IsPrimitiveRoot ζ s.p → s.v (ζ - 1) < s.v c → s.v c ≤ 1 → v u ≤ 1 →
    (∀ t, 1 ≤ v (u - t ^ s.p)) → v f = 1 → f = 1 + algebraMap w687479 E c ^ s.p * u → z ^ s.p = algebraMap E F f →
    σ z = algebraMap w687479 F ζ * z → ∃ w : Valuation F ℝ≥0,
      w596148 s w (v489398 w687479 (algebraMap E F φ) (algebraMap E F ∘ x)) (v ψ * (s.v (ζ - 1) / s.v c) ^ (s.p - 1)) ∧
        ∀ y, w (σ y - y) * s.v c ≤ s.v (ζ - 1) * w y

def w880266 : Prop := w135282 → w061316 → w338746 → w837202 fun E _ _ s v =>
  ∀ (g : ℕ) (T : Fin g → E) (ψ f : E) (c : w687479) (r : ℝ≥0), w167902 s v T → ψ ≠ 0 → v (f - 1) ≤ r →
    r < 1 → c ≠ 0 → s.v c < 1 → ∃ (v' : Valuation E ℝ≥0) (T' : Fin g → E) (k : w687479), w399005 s v' ∧
      w012146 v' T' ∧ v489398 w687479 ψ T = v489398 w687479 (ψ * algebraMap w687479 E c ^ g) T' ∧ v' ψ = v ψ ∧ k ≠ 0 ∧
        v' (f / algebraMap w687479 E k ^ s.p - 1) ≤ r * s.v c

def w429211 : Prop := w061316 → w539432 fun E F _ _ _ _ _ _ => ∀ (s : w267866)
  (v : Valuation F ℝ≥0) (ζ : w687479) (z : F) (f : E), finrank E F = s.p →
    (∀ c, v (algebraMap w687479 F c) = s.v c) → IsPrimitiveRoot ζ s.p → E⟮z⟯ = ⊤ → z ^ s.p = algebraMap E F f →
    v (algebraMap E F f - 1) ≤ s.v (ζ - 1) ^ s.p → w940079 E v ((z - 1) / algebraMap w687479 F (ζ - 1))

end w439130.w611278.Dual.Lift
