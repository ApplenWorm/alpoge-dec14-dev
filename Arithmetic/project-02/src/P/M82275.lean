import P.M25365

noncomputable section

namespace w439130.w893729

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain w285463

variable {F : Type} [Field F] (C : w285463 F)

def w449557 {O : ValuationSubring F} {𝒳 : Scheme.{0}} [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (U : 𝒳.Opens)
    (θ : Ω[𝒳.functionField⁄Base t]) (y : 𝒳) (m : ℕ) : Prop := m = 1 ∨ ∀ a : O,
  v996365 t a ∈ Submodule.span (w461946 y) {c | ∃ f ∈ v124024 U, D (Base t) _ f = c • θ} →
    a ∈ IsLocalRing.maximalIdeal O ^ m

def w111095 (O : ValuationSubring F) (s : ℝ) : Prop := ∃ (ν : ℕ) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳)
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (m : 𝒳 → ℕ), w521055 C O ν t i ∧ (∀ y, 0 < m y) ∧
    (∀ y, ∃ U θ, y ∈ U ∧ w290935 t U θ ∧ ∀ z ∈ U, w449557 t U θ z (m z)) ∧
    ∀ (k : Type) [Field k] (o : Spec (.of k) ⟶ Spec (.of O)) (T : Finset (Spec (.of k) ⟶ 𝒳)),
      (∀ p ∈ T, p ≫ t = o ∧ ¬(t.stalkMap (p (IsLocalRing.closedPoint k))).hom.FormallySmooth) →
        ∑ p ∈ T, (1 / m (p (IsLocalRing.closedPoint k)) : ℝ) ≤ s

def w159855 (g : ℕ) (s : ℝ) : ℝ := if 6 * s ≤ 2 * g - 2 then 3 * s else 2 * g - 2 - (2 * g - 2) ^ 2 / (12 * s)

def w643836 : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ A : ℝ, ∀ (F E : Type)
  [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (C : w285463 F) (C' : w285463 E)
  (p : C'.X ⟶ C.X) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ), finrank ℚ F ≤ d →
  C.w236986 = g → v624124 p → C.w392824 S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, w111095 C (l.valuation F).valuationSubring s ∧ w159855 g s ≤ r l) →
    w433260 C' m (finrank F E * (m ^ 2 / 2 * (∑ l ∈ S, (r l + ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A))

def w101177 : Prop := ∀ (g d m : ℕ) (ε : ℝ), 2 ≤ g → 2 ≤ m → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (C : w285463 F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ),
  finrank ℚ F ≤ d → C.w236986 = g → C.w392824 S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, w111095 C (l.valuation F).valuationSubring s ∧ w159855 g s ≤ r l) →
    v838020 C m - v838020 C 1 ≤ m * (m - 1) / 2 * (∑ l ∈ S, (r l + ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A

end w439130.w893729
