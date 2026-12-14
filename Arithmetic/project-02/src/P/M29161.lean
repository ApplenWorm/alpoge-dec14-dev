import P.M14091

noncomputable section

namespace w439130.w893729

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain w285463 IsLocalRing

def w440953 {𝒳 : Scheme.{0}} [IsIntegral 𝒳] (c : 𝒳 → 𝒳.functionField) : Prop := ∀ y, ∃ n > 0,
  ∃ (s : 𝒳.functionField) (W : 𝒳.Opens), y ∈ W ∧ IsAffineOpen W ∧ ∀ z, s / c z ^ n ∈ w461946 z ∧
    (z ∈ W ↔ w784698 z (s / c z ^ n))

variable {F : Type} [Field F] (C : w285463 F)

def w630664 (O : ValuationSubring F) (n : ℕ) : Prop := ∃ (ν : ℕ) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳)
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (m : 𝒳 → ℕ) (U : 𝒳 → 𝒳.Opens) (ω : Ω[𝒳.functionField⁄Base t])
  (c : 𝒳 → 𝒳.functionField), w521055 C O ν t i ∧
    (∀ y, y ∈ U y ∧ w290935 t (U y) (c y • ω) ∧ w449557 t (U y) (c y • ω) y (m y) ∧
      ∀ z ∈ U y, w784698 z (c y / c z)) ∧ w440953 c ∧
    ∃ (k : Type) (_ : Field k) (o : Spec (.of k) ⟶ Spec (.of O)) (T : Finset (Spec (.of k) ⟶ 𝒳)),
      (∀ p ∈ T, p ≫ t = o ∧ ¬(t.stalkMap (p (closedPoint k))).hom.FormallySmooth) ∧
        n ≤ ∑ p ∈ T, m (p (closedPoint k))

def w581314 [NumberField F] (h : ℝ) : Prop := ∀ (E : Type) [Field E] [NumberField E] [Algebra F E]
  (C' : w285463 E) (p : C'.X ⟶ C.X) (S : Finset (HeightOneSpectrum (𝓞 E))) (n : HeightOneSpectrum (𝓞 E) → ℕ),
  v624124 p → (∀ l ∈ S, w630664 C' (l.valuation E).valuationSubring (n l)) →
    ∑ l ∈ S, n l * Real.log (Ideal.absNorm l.asIdeal) ≤ finrank F E * h

def w942832 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F) (O : ValuationSubring F) (n : ℕ),
  O ≠ ⊤ → w630664 C O n → w256513 C O n

def w614886 : Prop := w389579 fun g _ _ _ C N e => w581314 C ((4 * g + 2) * N + e)

def w914504 : Prop := ∃ (C : w285463 ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.w236986 ∧
  w630664 C (l.valuation ℚ).valuationSubring 2

end w439130.w893729
