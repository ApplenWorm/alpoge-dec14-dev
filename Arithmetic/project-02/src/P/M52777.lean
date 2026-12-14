import P.M29161

noncomputable section

namespace w439130.w893729

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain w285463 IsLocalRing

def w735501 {F : Type} [Field F] (C : w285463 F) (O : ValuationSubring F) (m : ℕ) : Prop := ∃ (ν : ℕ)
  (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (U : 𝒳 → 𝒳.Opens)
  (ω : Ω[𝒳.functionField⁄Base t]) (c : 𝒳 → 𝒳.functionField), w521055 C O ν t i ∧ w440953 c ∧
    ∀ y, y ∈ U y ∧ w290935 t (U y) (c y • ω) ∧ ∀ z ∈ U y, w784698 z (c y / c z) ∧
      (¬(t.stalkMap z).hom.FormallySmooth → w449557 t (U y) (c y • ω) z m)

def w530660 : Prop := w389579 fun g _ _ _ C _ e => w581314 C ((2 * g + 1) / (g - 1) * (v838020 C 2 - v838020 C 1) + e)

def w951899 : Prop := w389579 fun g F _ _ C _ e => w581314 C ((4 * g + 2) * Real.log |(discr F : ℝ)| +
  (2 * g + 1) / (g - 1) * ∑ᶠ (l) (_ : v259673 C l ≠ 0), w514118 C l * Real.log (Ideal.absNorm l.asIdeal) + e)

def w969958 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g m : ℕ), 2 ≤ g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  ∃ (n : ℕ) (T : Fin n → w285463 F), ∀ C : w285463 F, C.w236986 = g →
    (∀ l, v259673 C l ≠ 0 → w735501 C (l.valuation F).valuationSubring m) → ∃ i, C.v896800 (T i)

def w776795 : Prop := ∀ m : ℕ, 0 < m → ∃ (C : w285463 ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.w236986 ∧
  v259673 C l ≠ 0 ∧ w735501 C (l.valuation ℚ).valuationSubring m ∧ w630664 C (l.valuation ℚ).valuationSubring m

end w439130.w893729
