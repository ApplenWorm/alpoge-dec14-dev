module
public import P.M50497

@[expose] public section

noncomputable section

namespace w439130.w290523.w451509

open w351061 w439130.w165611 IsDedekindDomain NumberField Real Module Height

def w852305 (E C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, ∃ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ), e ≤ E d n ∧ G.IsHomogeneous e ∧
    ¬ (∑ i, MvPolynomial.X i) ∣ G ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ t : Fin 4 → F, Function.Injective t → MvPolynomial.aeval t G ≠ 0 →
        logHeight (w859052 t) ≤ w809933 (w293615 t) +
          1 / ((n : ℝ) + 1) * w287236 (w293615 t) + log |(discr F : ℝ)| + (C d n : ℝ)

def w067879 : Prop :=
  ∀ E C : ℕ → ℕ → ℕ → ℕ, w451509.w725886 E C → w852305 (fun d n => 4 * E 5 d n) (C 5)

end w439130.w290523.w451509
