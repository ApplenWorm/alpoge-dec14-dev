module
public import P.M53531

@[expose] public section

noncomputable section

namespace w439130.w165611

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def w444563 : Prop :=
  ∀ δ, 2 ≤ δ → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (f : w247009 F δ) (x : Fin 2 → F),
    f.w504043 x → logHeight x ≤ C * f.size

def v647082 : Prop :=
  ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Set F) (J : ℝ), 1 ≤ J → (∀ t ∈ S, logHeight₁ t ≤ J) → IntermediateField.adjoin ℚ S = ⊤ →
      log |(discr F : ℝ)| ≤ C * J

def v286976 : Prop :=
  ∀ (d : ℕ) (J : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    {t : F | logHeight₁ t ≤ J}.encard ≤ B

end w439130.w165611
