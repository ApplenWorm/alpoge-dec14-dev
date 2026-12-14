import P.M71087

noncomputable section
namespace w439130.w906888
open NumberField IsDedekindDomain Module

def w836812 (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def v088870 (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  B * ((1 + Real.log (finrank ℚ F)) ^ B + w836812 F)

def w213915 (A : ℕ → ℕ) : Prop := ∀ n d : ℕ, w351061.w588642 d (1 / (n + 1)) (A n)

def w426654 {F : Type} [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : v.intValuation (MvPolynomial.eval ![a, b] G) < max (v.intValuation a)
        (v.intValuation b) ^ q),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end w439130.w906888
