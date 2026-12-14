import P.M82275
import P.M67448

noncomputable section

namespace w439130.w893729

open Module NumberField IsDedekindDomain w285463

variable {F : Type} [Field F] [NumberField F] (C : w285463 F) (l : HeightOneSpectrum (𝓞 F))

def w514118 : ℝ :=
  sInf (insert (2 * C.w236986 - 2 : ℝ) (w159855 C.w236986 '' {s | w111095 C (l.valuation F).valuationSubring s}))

def w927942 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F) (l : HeightOneSpectrum (𝓞 F)),
  2 ≤ C.w236986 → 0 ≤ w514118 C l ∧ w514118 C l ≤ w353121 C l ∧
    ∀ s, w111095 C (l.valuation F).valuationSubring s → w514118 C l ≤ w159855 C.w236986 s

def w102330 : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (C : w285463 F), finrank ℚ F ≤ d → C.w236986 = g → v838020 C 2 - v838020 C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : v259673 C l ≠ 0), (w514118 C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + A

end w439130.w893729
