import P.M52777

noncomputable section

namespace w439130.w893729

open Module NumberField IsDedekindDomain w285463

structure v798222 {F : Type} [Field F] [NumberField F] (C : w285463 F) (g : ℕ) (ε A : ℝ) : Prop where
  nodal : v838020 C 2 - v838020 C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
    (1 + ε) * ∑ᶠ l, w353121 C l * Real.log (Ideal.absNorm l.asIdeal) + A
  w717044 : v838020 C 2 - v838020 C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : v259673 C l ≠ 0), (w514118 C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + A
  w408426 : w581314 C ((4 * g + 2 + ε) * (Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : v259673 C l ≠ 0), Real.log (Ideal.absNorm l.asIdeal)) + A)
  w814668 : w581314 C ((4 * g + 2 + ε) * Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : v259673 C l ≠ 0), ((2 * g + 1) / (g - 1) * w514118 C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + A)

def w374723 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d n : ℕ) (F : Type) [Field F] [NumberField F]
  (C : w285463 F), 2 ≤ g → finrank ℚ F ≤ d → C.w236986 = g → v798222 C g (1 / (n + 1)) (A (g, d, n))

def w233065 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d n : ℕ) (F : Type) [Field F] [NumberField F]
  (C : w285463 F) (e : ℝ), 2 ≤ g → finrank ℚ F ≤ d → C.w236986 = g → e = (Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : v259673 C l ≠ 0), Real.log (Ideal.absNorm l.asIdeal)) / (n + 1) + A (g, d, n) →
      w581314 C ((2 * g + 1) / (g - 1) * (v838020 C 2 - v838020 C 1) + e) ∧
        4 * (g - 1) * v838020 C 1 ≤ g * (v838020 C 2 - v838020 C 1) + e

def w979106 : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d m : ℕ) (F : Type) [Field F] [NumberField F]
  (C : w285463 F), 2 ≤ g → finrank ℚ F ≤ d → C.w236986 = g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  (∀ l, v259673 C l ≠ 0 → w735501 C (l.valuation F).valuationSubring m) →
    ∑ᶠ (l) (_ : v259673 C l ≠ 0), Real.log (Ideal.absNorm l.asIdeal) ≤ A (g, d) * (Real.log |(discr F : ℝ)| + 1)

end w439130.w893729
