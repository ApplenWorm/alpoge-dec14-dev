import P.M25365

noncomputable section

namespace w439130.w893729

open Module NumberField IsDedekindDomain w285463

variable {F : Type} [Field F] [NumberField F] (C : w285463 F) (l : HeightOneSpectrum (𝓞 F))

def v259673 : ℕ∞ := ⨅ (ν : ℕ) (_ : w459834 C (l.valuation F).valuationSubring ν), (ν : ℕ∞)

def w353121 : ℕ := (min ((2 * C.w236986 - 2 : ℕ) : ℕ∞) (3 * v259673 C l)).toNat

def w002254 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F), {l | v259673 C l ≠ 0}.Finite ∧
  ∀ l, v259673 C l = 0 ↔ C.v718286 (l.valuation F).valuationSubring

def v307400 : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (C : w285463 F), finrank ℚ F ≤ d → C.w236986 = g → v838020 C 2 - v838020 C 1 ≤
    (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| + (1 + ε) * ∑ᶠ l, w353121 C l * Real.log (Ideal.absNorm l.asIdeal) + A

end w439130.w893729
