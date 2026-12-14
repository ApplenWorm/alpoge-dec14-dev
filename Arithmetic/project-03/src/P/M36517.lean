module
public import P.M38405

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual.w366615
open MvPolynomial
open scoped NNReal

def w233637 : Prop := ∀ (F : Type) [Field F] [Algebra w687479 F] (s : w267866) (v : Valuation F ℝ≥0) (g : ℕ)
  (T : Fin g → F), w135282 → w399005 s v → w012146 v T → ∃ D : Fin g → Derivation w687479 F F,
    (∀ i j, D j (T i) = if i = j then 1 else 0) ∧ (∀ j f, v f ≤ 1 → v (D j f) ≤ 1) ∧
      ∀ j f, v f < 1 → v (D j f) < 1

def w082085 : Prop := ∀ (F : Type) [Field F] [Algebra w687479 F] (s : w267866) (v : Valuation F ℝ≥0) (g : ℕ)
  (T : Fin g → F) (P : MvPolynomial (Fin g) w687479), (∀ c, v (algebraMap w687479 F c) = s.v c) → (∀ i, v (T i) ≤ 1) →
  (∀ c, s.v c ≤ 1 → ∃ n : ℕ, 0 < n ∧ s.v (c ^ s.p ^ n - c) < 1) →
  (∀ m, s.v (P.coeff m) ≤ 1) → (∃ m, s.v (P.coeff m) = 1) → (∀ m, s.v (P.coeff m) = 1 → ∀ j, s.p ∣ m j) →
  0 < P.totalDegree → v (aeval T P) < 1 →
    ∃ Q : MvPolynomial (Fin g) w687479, (∀ m, s.v (Q.coeff m) ≤ 1) ∧ (∃ m, s.v (Q.coeff m) = 1) ∧
      Q.totalDegree < P.totalDegree ∧ v (aeval T Q) < 1

end w439130.w611278.Dual.w366615
