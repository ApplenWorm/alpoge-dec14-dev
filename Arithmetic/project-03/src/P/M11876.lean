module
public import P.M71087
public import P.M87205

@[expose] public section

noncomputable section

namespace w439130.w250134

open NumberField IsDedekindDomain IntermediateField Module w351061

def w779398 (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K] (n : ℕ) (B : ℝ) : Prop :=
  ∃ (z : Fin 2 → K) (G : MvPolynomial (Fin 2) F), adjoin F (Set.range z) = ⊤ ∧ Irreducible G ∧
    MvPolynomial.aeval z G = 0 ∧ G.totalDegree ≤ n ∧ ∑ m ∈ G.support, ht (G.coeff m) ≤ B

def w969218 (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  1 + (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal)) / finrank ℚ F + Real.log |(discr F : ℝ)|

def w702303 (g d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K L : Type) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L] [Algebra (AlgebraicClosure F) L]
      [IsScalarTower F K L] [IsScalarTower F (AlgebraicClosure F) L],
      Algebra.IsPushout F K (AlgebraicClosure F) L → w563048.V.w523590 (AlgebraicClosure F) L →
      w563048.V.w236986 (AlgebraicClosure F) L = g →
      ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ l ∉ S, w127933 K (AlgebraicClosure F) L l) →
        w779398 F K (8 * g - 8) (A * w969218 F S)

def w693092 : Prop := ∀ g d : ℕ, 2 ≤ g → ∃ A : ℝ, w702303 g d A

end w439130.w250134
