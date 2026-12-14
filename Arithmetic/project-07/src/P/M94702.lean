module
public import P.M01398

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section Local

variable {L : Type} [Field L] [NumberField L]

noncomputable def w642484 (p A : ℕ) (w : HeightOneSpectrum (𝓞 L)) (j₁ j₂ : L) : ℝ :=
  (A / p : ℝ) * (min 0 (w698702 w j₁ : ℝ) + min 0 (w698702 w j₂ : ℝ))

def w093904 (p A N : ℕ) (ρ j₁ j₂ : L) (w : HeightOneSpectrum (𝓞 L)) (g : ℝ) : Prop :=
  w642484 p A w j₁ j₂ + N * g ≤ w698702 w ρ

noncomputable def w627568 {F : Type} [Field F] [NumberField F] (M p : ℕ) (j : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : w698702 v (6 * p : F) = 0 ∧
      ((0 < -w698702 v j ∧ -w698702 v j < M) ∨ (0 < w698702 v j ∧ ¬ (3 : ℤ) ∣ w698702 v j) ∨
        (0 < w698702 v (j - 1728) ∧ ¬ (2 : ℤ) ∣ w698702 v (j - 1728)))),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end Local

def w565142 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ρ j₁ j₂ : L) (p N A : ℕ)
    (g : HeightOneSpectrum (𝓞 L) → ℝ),
    p.Prime → 0 < N → A ≤ 10 ^ 8 * p * N → ρ ≠ 0 → (∀ w, 0 ≤ g w) →
    (∀ w, w093904 p A N ρ j₁ j₂ w (g w)) →
    (∀ σ : L →+* ℂ,
      log ‖σ ρ‖ ≤ 10 ^ 30 * N * (log⁺ ‖σ j₁‖ + log⁺ ‖σ j₂‖ + log p ^ 3)) →
      (∑ᶠ w, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
        2 * 10 ^ 30 * (ht j₁ + ht j₂ + log p ^ 3)

open Classical in
def w329416 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W₁ W₂ : WeierstrassCurve K) (σ₀ : K →+* ℂ) (p : ℕ)
    [Fact p.Prime], W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → 1000 ≤ p →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (_ : IsGalois K L) (ι : L →+* ℂ) (ζ : L) (W : Fin 2 → WeierstrassCurve K)
      (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point) (τ : Fin 2 → ℍ),
      W 0 = W₁ ∧ W 1 = W₂ ∧ IsPrimitiveRoot ζ p ∧ ι.comp (algebraMap K L) = σ₀ ∧
      (W₁ = W₂ → τ 0 = τ 1 ∧ ∀ v, (e 0 v).xRep 0 = (e 1 v).xRep 0) ∧
      (∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) ∧
      (∀ i, ∃ Λ : PeriodPair, w266749 ((W i).map (ι.comp (algebraMap K L))) Λ ∧
        (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v, v ≠ 0 →
          ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
            ι (algebraMap K L (W i).b₂) / 12) ∧
      (∀ (σ : L ≃ₐ[K] L) i (M : Matrix (Fin 2) (Fin 2) (ZMod p)),
        (∀ v, WeierstrassCurve.Affine.Point.map (W' := W i) (σ : L →ₐ[K] L) (e i v) =
          e i (M.mulVec v)) →
          σ ζ = ζ ^ M.det.val) ∧
      ∀ (t : ZMod p) (N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → w012249 p)
        (n : ℕ)
        (m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p)
        (R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ), w076961 t N A r b β n m R →
        ∀ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ.det = t → ∃ ρ : L, ι ρ = R ψ (τ 0) (τ 1) ∧
          (∀ w, w642484 p A w (algebraMap K L (w420111 W₁)) (algebraMap K L (w420111 W₂)) ≤
            w698702 w ρ) ∧
          ∀ σ : L →+* ℂ, ∃ (ψ' : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ₁ τ₂ : ℍ), ψ'.det = t ∧
            w949631 τ₁ = σ (algebraMap K L (w420111 W₁)) ∧ w949631 τ₂ = σ (algebraMap K L (w420111 W₂)) ∧
            σ ρ = R ψ' τ₁ τ₂

def w319051 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (σ : F →+* ℂ) (p M : ℕ), W.Δ ≠ 0 →
    w188622 W σ →
    p.Prime → 1000 ≤ p → 1 ≤ M → M ^ 2 ≤ p → ¬ w763110 W p →
      (p : ℝ) ^ (1 / 4 : ℝ) * w627568 M p (w420111 W) ≤
        10 ^ 36 * (ht (w420111 W) + log p ^ 3)

def w207827 : Prop := w860681 → w319051

def w799226 : Prop := w860681 → w533890 ∧ w597076

def w249816 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ c : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ c → w897408 F κ c →
    ∀ (j : F) (p : ℕ), p.Prime →
      10 ^ 40 * (log p ^ 3 + 1) ≤ (1 - 5 * κ / 6) * (p : ℝ) ^ (1 / 4 : ℝ) →
      (p : ℝ) ^ (1 / 4 : ℝ) * w627568 ⌈8 / (1 - 5 * κ / 6)⌉₊ p j ≤
        10 ^ 36 * (ht j + log p ^ 3) →
        ht j + 1 ≤ 100 * (1 + c) * log p / (1 - 5 * κ / 6)

def w543919 : Prop :=
  w249816 → w319051 → w533890 → w830090

def w475894 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (j : F) : Prop :=
  w698702 v j < 0 ∨ (0 < w698702 v j ∧ ¬ (3 : ℤ) ∣ w698702 v j) ∨
    (0 < w698702 v (j - 1728) ∧ ¬ (2 : ℤ) ∣ w698702 v (j - 1728))

noncomputable def w496085 {F : Type} [Field F] [NumberField F] (M p : ℕ) (j₁ j₂ : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : w698702 v (6 * p : F) = 0 ∧ -(M : ℤ) < w698702 v j₁ ∧
      -(M : ℤ) < w698702 v j₂ ∧ (w475894 v j₁ ∨ w475894 v j₂)),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def w613970 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (p M : ℕ), W₁.Δ ≠ 0 →
    W₂.Δ ≠ 0 → w169197 W₁ W₂ → p.Prime → 1000 ≤ p → 1 ≤ M → M ^ 2 ≤ p → w999710 W₁ W₂ p →
      (p : ℝ) ^ (1 / 4 : ℝ) * w496085 M p (w420111 W₁) (w420111 W₂) ≤
        10 ^ 36 * (ht (w420111 W₁) + ht (w420111 W₂) + log p ^ 3)

def w523601 : Prop := w860681 → w613970

def w217311 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ c : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ c → w897408 F κ c →
    ∀ (j₁ j₂ : F) (p : ℕ), p.Prime →
      10 ^ 40 * (log p ^ 3 + 1) ≤ (1 - 5 * κ / 6) * (p : ℝ) ^ (1 / 4 : ℝ) →
      (p : ℝ) ^ (1 / 4 : ℝ) * w496085 ⌈8 / (1 - 5 * κ / 6)⌉₊ p j₁ j₂ ≤
        10 ^ 36 * (ht j₁ + ht j₂ + log p ^ 3) →
        ht j₁ + ht j₂ + 1 ≤ 200 * (1 + c) * log p / (1 - 5 * κ / 6)

end w387988
