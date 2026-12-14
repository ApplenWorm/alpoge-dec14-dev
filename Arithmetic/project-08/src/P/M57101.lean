module
public import P.M03204
public import P.M53530

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

def w937355 {K : Type} [Field K] (j : K) : WeierstrassCurve K :=
  ⟨1, 0, 0, -36 / (j - 1728), -1 / (j - 1728)⟩

def w163464 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) : Prop :=
  IsNonarchimedean v ∧ (1 : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) ∈ D ∧
    (∀ x : F, x ≠ 0 → v (algebraMap F _ x) = (Ideal.absNorm w.asIdeal : ℝ) ^ (-w698702 w x)) ∧
    (∀ σ ∈ D, ∀ x, v (σ x) = v x) ∧
    ∀ x : AlgebraicClosure F, ∃ (s : Finset (AlgebraicClosure F)) (c : F),
      (∀ y, y ∈ s ↔ ∃ σ ∈ D, σ x = y) ∧ v (∏ y ∈ s, y) = v (algebraMap F _ c)

def w453045 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
    ∃ v D, w163464 w v D

def w404562 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (p : ℕ)
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (ζ : AlgebraicClosure F),
    p.Prime → w163464 w v D → w.valuation F (p : F) < 1 → IsPrimitiveRoot ζ p →
      p - 1 ≤ finrank ℚ F * {y | ∃ σ ∈ D, σ ζ = y}.ncard

def w077175 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 → w420111 W ≠ 0 →
    w420111 W ≠ 1728 → (w937355 (w420111 W)).Δ ≠ 0 ∧ w420111 (w937355 (w420111 W)) = w420111 W ∧
      ∃ φ : w316265 W ≃+ w316265 (w937355 (w420111 W)),
        (∀ σ, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
          ∀ P, φ (w465311 W σ P) = s • w465311 (w937355 (w420111 W)) σ (φ P)) ∧
        ∀ (p : ℕ) (T : w316265 W), addOrderOf T = p →
          w546650 (W.baseChange (AlgebraicClosure F)) p T =
          w546650 ((w937355 (w420111 W)).baseChange (AlgebraicClosure F)) p (φ T)

def w031985 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point), IsNonarchimedean v → w689465 v W → 3 ≤ p →
    Function.Injective e → (∀ a, w824528 v W (e a) = 1) ∨
      ∃ u : Fin 2 → ZMod p, u ≠ 0 ∧ (∀ c : ZMod p, w824528 v W (e (c • u)) = 1) ∧
        ∀ a b, w824528 v W (e a) = w824528 v W (e b) →
        (∃ c : ZMod p, a - b = c • u) ∨ ∃ c : ZMod p, a + b = c • u

def w066077 : Prop := w419614 → w031985

def w500952 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point), IsNonarchimedean v → w689465 v W → p.Prime → 5 ≤ p →
    v (p : K) < 1 → addOrderOf T = p → (∀ k : ℕ, w824528 v W (k • T) = 1) →
      1 ≤ v (w546650 W p T) * v W.b₈ ^ (p - 1)

def w189905 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 F)) (e : (Fin 2 → ZMod p) →+ w316265 W), W.Δ ≠ 0 →
    5 ≤ p → w.valuation F (p : F) < 1 → w900482 W p e →
    12 * w698702 w (p : F) < -((p : ℤ) ^ 2 - 1) * w698702 w (w420111 W) →
      ∃ (v : AbsoluteValue (AlgebraicClosure F) ℝ)
        (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (u : Fin 2 → ZMod p),
        w163464 w v D ∧ u ≠ 0 ∧
        v (algebraMap F _ (w420111 W)) ^ (p - 1) ≤
          v (w546650 (W.baseChange (AlgebraicClosure F)) p (e u)) ∧
        (∀ σ ∈ D, ∃ s : ZMod p, (s = 1 ∨ s = -1) ∧
          ∀ a, ∃ c : ZMod p, w465311 W σ (e a) = e (s • a + c • u)) ∧
        ∀ ζ : AlgebraicClosure F, IsPrimitiveRoot ζ p →
          p - 1 ≤ finrank ℚ F * {y | ∃ σ ∈ D, σ ζ = y}.ncard

def w813965 : Prop :=
  w453045 → w404562 → w077175 → w031985 → w500952 →
    w293809 → w189905

def w573400 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 F)) (e : (Fin 2 → ZMod p) →+ w316265 W), W.Δ ≠ 0 →
    20 ≤ p → w.valuation F (p : F) < 1 → w900482 W p e →
    12 * w698702 w (p : F) < -((p : ℤ) ^ 2 - 1) * w698702 w (w420111 W) →
    ∀ S : Finset (ZMod p), finrank ℚ F * S.card < p - 1 →
      ∃ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (u : Fin 2 → ZMod p) (t s : ZMod p),
        u ≠ 0 ∧ t ∉ S ∧ (s = 1 ∨ s = -1) ∧ w465311 W σ (e u) = e ((t * s) • u) ∧
        (∀ a, ∃ c : ZMod p, w465311 W σ (e a) = e (s • a + c • u)) ∧
        ∀ x y : F, w.valuation F x < 1 → w.valuation F y < 1 →
          w546650 (W.baseChange (AlgebraicClosure F)) p (e u) ^ 2 -
            algebraMap F _ x * w546650 (W.baseChange (AlgebraicClosure F)) p (e u) +
              algebraMap F _ y ≠ 0

def w901351 : Prop :=
  w189905 → w956258 → w447816 → w884543 → w726007 →
    w573400

def w865541 : Prop := w573400 → w112098

def w346742 : Prop := w573400 → w293809 → w433608

end w387988
