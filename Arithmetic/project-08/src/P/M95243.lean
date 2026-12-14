module
public import P.M31420

@[expose] public section

namespace w439130.v262029.v131027

open w351061 w387988 IsDedekindDomain NumberField Real Module
open scoped Classical

def w985259 (k : ℕ) (a b : ℤ) : ℕ :=
  if b = 1 then 12 else if k = 2 ∧ a = 1 then 16 else if k = 2 ∧ a = 2 then 8 else 0

noncomputable def w083999 {F : Type} [Field F] [NumberField F] (m k : ℕ) (x : F)
    (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  if v.valuation F (m : F) = 1 ∧ 0 ≤ w698702 v x then w985259 k (w698702 v x) (w698702 v (x - 1728)) else 0

def w330962 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (φ j : L) (p : ℕ) (g : HeightOneSpectrum (𝓞 L) → ℕ),
    φ ≠ 0 → 1 ≤ p → (∀ w, 3 * min 0 (w698702 w j) - 144 * w698702 w (p : L) + g w ≤ w698702 w φ) →
    (∀ σ : L →+* ℂ, ‖σ φ‖ ≤ (p : ℝ) ^ 300 * max 1 ‖σ j‖ ^ 3) →
      (∑ᶠ w, (g w : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ 3 * ht j + 444 * log p

def w683255 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (c₄ c₆ Δ y : L) (k : ℕ),
    1728 * Δ = c₄ ^ 3 - c₆ ^ 2 → Δ ≠ 0 → y ≠ 0 → w.valuation L 6 = 1 → 0 ≤ w698702 w (c₄ ^ 3 / Δ) →
    (k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ w698702 w Δ) → 0 ≤ w698702 w (y ^ 24 / Δ ^ (2 * k)) →
      (w985259 k (w698702 w (c₄ ^ 3 / Δ)) (w698702 w (c₄ ^ 3 / Δ - 1728)) : ℤ) ≤ w698702 w (y ^ 24 / Δ ^ (2 * k))

def w550955 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (p : ℕ) [Fact p.Prime],
    IsCyclotomicExtension {p} F L → ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)),
      w.asIdeal.under (𝓞 F) = v.asIdeal → v.valuation F (p : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1

def w696447 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
    (∀ w : HeightOneSpectrum (𝓞 L), ∃ v : HeightOneSpectrum (𝓞 F), w.asIdeal.under (𝓞 F) = v.asIdeal) ∧
    ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (x : F), w.asIdeal.under (𝓞 F) = v.asIdeal →
      w698702 w (algebraMap F L x) = w.asIdeal.ramificationIdx (𝓞 F) * w698702 v x

def w955617 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (x : F) (m k : ℕ),
    (∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)), w.asIdeal.under (𝓞 F) = v.asIdeal →
      v.valuation F (m : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1) →
    (∑ᶠ v, (w083999 m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      (∑ᶠ w, (w083999 m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L

def w595032 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F) (m : ℕ), 1 ≤ m →
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), ((max 0 (w698702 v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F ≤ ht x ∧
      ht (x - 1728) ≤ ht x + log 3456 ∧
      (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) ≠ 1), log (Ideal.absNorm v.asIdeal)) /
        finrank ℚ F ≤ log m

def w257642 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p k : ℕ), W.Δ ≠ 0 → 3 ≤ p →
    (k = 2 ∨ k = 10 ∧ ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F ((6 * p : ℕ) : F) = 1 →
      0 ≤ w698702 v (w420111 W) → (3 : ℤ) ∣ w698702 v W.Δ) →
    w280357 (w420111 W) ≤ 1 / p * ht (w420111 W) + log p →
    (∑ᶠ v, (w083999 (6 * p) k (w420111 W) v : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      3 * ht (w420111 W) + 444 * log p →
      w647290 (w420111 W / 1728) ≤ (23 / 24 + 1 / p) * ht (w420111 W) + 50 * log p

def w906950 : Prop := w595032 → w257642

def w644260 : Prop :=
  w330962 → w683255 → w550955 → w696447 → w955617 → w257642 →
    w682324

end w439130.v262029.v131027
