import P.M90412

noncomputable section

namespace w439130.w893729

open CategoryTheory Module NumberField IsDedekindDomain w285463

variable {F : Type} [Field F] [NumberField F] (C : w285463 F)

def w483221 (m : ℕ) : Set ℝ := {h | ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (C' : w285463 E)
  (p : C'.X ⟶ C.X), v624124 p → w433260 C' m (finrank F E * h)}

def v838020 (m : ℕ) : ℝ := sInf (w483221 C m)

def w697256 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F) (m : ℕ), 2 ≤ C.w236986 → 0 < m →
  (w483221 C m).Nonempty ∧ BddBelow (w483221 C m)

def w078805 : Prop := ∀ (g d m : ℕ) (ε : ℝ), 2 ≤ g → 2 ≤ m → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (C : w285463 F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℕ), finrank ℚ F ≤ d →
  C.w236986 = g → C.w392824 S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ ν, w459834 C (l.valuation F).valuationSubring ν ∧ 3 * ν ≤ r l) →
    v838020 C m - v838020 C 1 ≤ m * (m - 1) / 2 * (∑ l ∈ S, (r l + ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A

end w439130.w893729
