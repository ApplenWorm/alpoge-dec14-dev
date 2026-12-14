module
public import P.M53531

@[expose] public section

noncomputable section

namespace w439130.w165611

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def v234420 : Prop :=
  ∀ δ, 2 ≤ δ → ∃ c > (0 : ℝ), ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : w247009 F δ),
    f.v645707 → (finrank ℚ F : ℝ) ≤ c * f.size → ∀ u : Fin k → Fin 2 → F, (∀ i, f.w504043 (u i)) →
      (∀ s, w693082 (choice f u s)) → ∃ s, c * k ^ 4 * f.size ≤ w287236 (choice f u s)

def w597018 : Prop :=
  ∀ δ, 1 ≤ δ → ∀ k e, ∃ B : ℕ, ∀ G : MvPolynomial (Fin k × Fin 2) ℤ, w113220 G e →
    ∀ (F : Type) [Field F] [NumberField F] (f : w247009 F δ), ¬ f.w153270 B → ∃ u : Fin k → Fin 2 → F,
      (∀ i, f.w504043 (u i)) ∧ ∀ s, w693082 (choice f u s) ∧ aeval (fun p => choice f u s p.1 p.2) G ≠ 0

end w439130.w165611
