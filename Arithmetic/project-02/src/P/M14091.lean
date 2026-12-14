import P.M78892

noncomputable section

namespace w439130.w893729

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain w285463 IsLocalRing

variable {F : Type} [Field F] (C : w285463 F)

def w256513 (O : ValuationSubring F) (n : ℕ) : Prop := ∃ (ν : ℕ) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳)
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (m : 𝒳 → ℕ) (U : 𝒳 → 𝒳.Opens) (ω : Ω[𝒳.functionField⁄Base t])
  (c : 𝒳 → 𝒳.functionField), w521055 C O ν t i ∧
    (∀ y, y ∈ U y ∧ w290935 t (U y) (c y • ω) ∧ w449557 t (U y) (c y • ω) y (m y)) ∧
    ∃ (k : Type) (_ : Field k) (o : Spec (.of k) ⟶ Spec (.of O)) (r N : ℕ) (p : Fin r → (Spec (.of k) ⟶ 𝒳))
      (s : Fin N → 𝒳.functionField) (a : Fin r → Fin N → k),
      (∀ i, p i ≫ t = o ∧ ¬(t.stalkMap (p i (closedPoint k))).hom.FormallySmooth) ∧
      (∀ j y, s j / c y ^ 2 ∈ v124024 (U y)) ∧ (∀ i j, v230335 (p i) (s j / c (p i (closedPoint k)) ^ 2) (a i j)) ∧
      LinearIndependent k a ∧ n ≤ ∑ i, m (p i (closedPoint k))

def w262848 [NumberField F] (h : ℝ) : Prop := ∀ (E : Type) [Field E] [NumberField E] [Algebra F E]
  (C' : w285463 E) (p : C'.X ⟶ C.X) (S : Finset (HeightOneSpectrum (𝓞 E))) (n : HeightOneSpectrum (𝓞 E) → ℕ),
  v624124 p → (∀ l ∈ S, w256513 C' (l.valuation E).valuationSubring (n l)) →
    ∑ l ∈ S, n l * Real.log (Ideal.absNorm l.asIdeal) ≤ finrank F E * h

def w389579 (p : ℕ → ∀ (F : Type) [Field F] [NumberField F], w285463 F → ℝ → ℝ → Prop) : Prop :=
  ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (N : ℝ), finrank ℚ F ≤ d → C.w236986 = g → C.w392824 S →
    N = ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)| → p g F C N (ε * N + A)

def w795810 : Prop := w389579 fun g _ _ _ C _ e =>
  w262848 C ((2 * g + 1) / (g - 1) * (v838020 C 2 - v838020 C 1) + e)

def w700385 : Prop := w389579 fun g _ _ _ C _ e => 4 * (g - 1) * v838020 C 1 ≤ g * (v838020 C 2 - v838020 C 1) + e

def w321121 : Prop := w389579 fun g _ _ _ C N e => w262848 C ((4 * g + 2) * N + e)

def w176913 : Prop := w389579 fun g F _ _ C _ e => w262848 C ((4 * g + 2) * Real.log |(discr F : ℝ)| +
  (2 * g + 1) / (g - 1) * ∑ᶠ (l) (_ : v259673 C l ≠ 0), w514118 C l * Real.log (Ideal.absNorm l.asIdeal) + e)

def w824275 : Prop := w389579 fun g _ _ _ C N e => v838020 C 1 ≤ g / 2 * N + e

def w881225 : Prop := w389579 fun g F _ _ C _ e => v838020 C 1 ≤ g / 2 * Real.log |(discr F : ℝ)| +
  g / (4 * (g - 1)) * ∑ᶠ (l) (_ : v259673 C l ≠ 0), w514118 C l * Real.log (Ideal.absNorm l.asIdeal) + e

def w456426 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (η : ℝ), 2 ≤ g → 0 < η →
  ∃ (n : ℕ) (T : Fin n → w285463 F), ∀ C : w285463 F, C.w236986 = g → (∀ l, v259673 C l ≠ 0 → ∃ k : ℕ,
    w256513 C (l.valuation F).valuationSubring k ∧ (2 * g + 1) * w514118 C l + η ≤ (g - 1) * k) →
      ∃ i, C.v896800 (T i)

def w512562 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g m : ℕ), 2 ≤ g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  ∃ (n : ℕ) (T : Fin n → w285463 F), ∀ C : w285463 F, C.w236986 = g → (∀ l, v259673 C l ≠ 0 → ∃ ν : ℕ,
    w111095 C (l.valuation F).valuationSubring (ν / m) ∧
      w256513 C (l.valuation F).valuationSubring (ν * m)) → ∃ i, C.v896800 (T i)

def w881187 : Prop := ∃ (C : w285463 ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.w236986 ∧
  w256513 C (l.valuation ℚ).valuationSubring 2

def w857386 : Prop := ∀ m : ℕ, 0 < m → ∃ (C : w285463 ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.w236986 ∧
  v259673 C l ≠ 0 ∧ w111095 C (l.valuation ℚ).valuationSubring (1 / m) ∧
    w256513 C (l.valuation ℚ).valuationSubring m

end w439130.w893729
