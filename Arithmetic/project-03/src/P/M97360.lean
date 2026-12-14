module
public import P.M53531

@[expose] public section

noncomputable section

namespace w439130.w165611

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def w361094 : Prop :=
  ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), w113220 G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, w693082 x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (w315635 x) ≤ w809933 x + ε * w287236 x + log |(discr F : ℝ)| + C

def w575406 : Prop := w351061.w818979 → w361094

end w439130.w165611
