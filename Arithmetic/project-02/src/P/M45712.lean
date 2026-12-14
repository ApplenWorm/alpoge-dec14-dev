import P.M44278
import P.M52777

noncomputable section
namespace w439130.w893729.w052580
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain w285463 IsLocalRing
open scoped NNReal

def w506314 : Prop := w905337 fun {F E} _ _ _ _ _ C C' _ f i => w887255 C' f i → ∀ (m n : ℕ)
  (ξ : Fin n → v019152 C' f i m) (s : Fin n → C'.field) (t : C'.field) (a : ℝ≥0), 0 < m → w012146 C' f i m ξ s t → 0 < a →
    v838020 C m = w885298 C' a ξ s t / finrank F E + finrank ℚ F * (n * m / 2 * Real.log a)

def w364378 : Prop := ∀ (F : Type) [Field F] (O : ValuationSubring F) [IsDiscreteValuationRing O] (𝒳 : Scheme.{0})
  [IsIntegral 𝒳] (f : 𝒳 ⟶ Spec (.of O)) U θ (y : 𝒳) (m k : ℕ), θ ≠ 0 → w290935 f U θ → y ∈ U →
    w449344 f (maximalIdeal O) y m → (w449557 f U θ y k ↔ k ≤ m)

def w280170 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F) (l : HeightOneSpectrum (𝓞 F))
  (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (v349236 l))) (i : C.X ⟶ 𝒳) (ν : ℕ),
    (∃ _ : IsIntegral 𝒳, w521055 C _ ν f i) ↔ w887255 C f i ∧ ENat.card (v617641 f (maximalIdeal _)) ≤ ν

def w990102 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F) (l : HeightOneSpectrum (𝓞 F)),
  v259673 C l = v885041 C l ∧ (2 ≤ C.w236986 → w514118 C l = v918804 C l) ∧
    (∀ m, w735501 C (l.valuation F).valuationSubring m ↔ w848343 C l m) ∧
    ∀ n, w630664 C (l.valuation F).valuationSubring n ↔ ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (v349236 l)))
      (i : C.X ⟶ 𝒳), v776336 C f i ∧ n ≤ ∑ᶠ q : v617641 f (maximalIdeal _), q.1.2

def w267189 : Prop := w905337 fun {F E} _ _ _ _ _ C C' _ f i => v776336 C' f i →
  ∀ h, w581314 C h → w579827 f / finrank F E ≤ h

def w901236 (g d : ℕ) (ε A : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F) (Δ : ℝ)
  (N : HeightOneSpectrum (𝓞 F) → ℝ), finrank ℚ F ≤ d → C.w236986 = g → Δ = Real.log |(discr F : ℝ)| →
  (∀ l, N l = Real.log (Ideal.absNorm l.asIdeal)) →
    v838020 C 2 - v838020 C 1 ≤ (2 * g - 2 + ε) * Δ + (1 + ε) * ∑ᶠ l, w353121 C l * N l + A ∧
    w581314 C ((4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : v259673 C l ≠ 0), N l) + A) ∧
    v838020 C 2 - v838020 C 1 ≤ (2 * g - 2 + ε) * Δ + ∑ᶠ (l) (_ : v259673 C l ≠ 0), (w514118 C l + ε) * N l + A ∧
    w581314 C ((4 * g + 2 + ε) * Δ + ∑ᶠ (l) (_ : v259673 C l ≠ 0), ((2 * g + 1) / (g - 1) * w514118 C l + ε) * N l + A)

def w019237 : Prop := w002254 → ∀ (g d : ℕ) (ε A : ℝ), 2 ≤ g → w901236 g d ε A → w117800 g d ε A

def w609426 : Prop := w002254 → v307400 → w102330 → w614886 → w951899 → w969958 → w776795 →
  v798222 ∧ w600715 ∧ w710469

end w439130.w893729.w052580
