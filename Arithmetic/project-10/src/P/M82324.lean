module

public import P.M10332
public import P.M78254

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups Classical

def w179453 : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [IsAlgClosed E] [CharZero E] (S : Set E),
    S.Finite → (∀ f : E →ₐ[K] E, ∀ x ∈ S, f x ∈ S) → ∀ x ∈ S, IsAlgebraic K x

def w054086 : Prop :=
  ∀ (F : Type) [Field F] [Algebra F ℂ] (ι : AlgebraicClosure F →ₐ[F] ℂ) (W : WeierstrassCurve F)
    (n : ℕ), {T : (W.baseChange ℂ).toAffine.Point | n • T = 0}.Finite →
    ∀ T : (W.baseChange ℂ).toAffine.Point, n • T = 0 → T ∈ (Affine.Point.map (W' := W) ι).range

def w720439 : Prop := w179453 → w054086

def w926427 : Prop :=
  ∀ (A : Type) [AddCommGroup A] (p : ℕ) [Fact p.Prime], Nat.card {T : A // p • T = 0} = p ^ 2 →
    ∃ e : (Fin 2 → ZMod p) →+ A, Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range

def w945017 : Prop :=
  w617619 → w054086 → w926427 → w596839 → w293809

def w043450 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    (Function.support fun v : HeightOneSpectrum (𝓞 F) => w698702 v x).Finite ∧
    (x ≠ 0 → ∑ᶠ v : HeightOneSpectrum (𝓞 F), (w698702 v x : ℝ) * log (Ideal.absNorm v.asIdeal) =
      ∑ σ : F →+* ℂ, log ‖σ x‖) ∧
    Height.logHeight₁ x =
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), max (-(w698702 v x : ℝ)) 0 * log (Ideal.absNorm v.asIdeal) +
        ∑ σ : F →+* ℂ, log (max 1 ‖σ x‖)

def w684709 : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (p : ℕ) (T T' : W.toAffine.Point), p.Prime →
    addOrderOf T = p → addOrderOf T' = p → T' ∈ AddSubgroup.zmultiples T →
      w546650 W p T' = w546650 W p T

def w851068 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : w316265 W),
    p.Prime → addOrderOf T = p → (∀ σ, w465311 W σ T ∈ AddSubgroup.zmultiples T) →
      ∃ ρ : F, algebraMap F (AlgebraicClosure F) ρ =
        w546650 (W.baseChange (AlgebraicClosure F)) p T

def w380519 : Prop := w617619 → w684709 → w851068

def w874597 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : w316265 W) (ρ : F), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    algebraMap F (AlgebraicClosure F) ρ = w546650 (W.baseChange (AlgebraicClosure F)) p T →
      ∀ σ : F →+* ℂ, 1 ≤ C * (p : ℝ) ^ 12 * max 1 ‖σ (w420111 W)‖ * ‖σ ρ‖

def w635278 : Prop := w617619 → w413518 → w874597

def w630572 : Prop :=
  ∀ B : ℝ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j ρ : F), p.Prime → 3 ≤ p →
    ρ ≠ 0 → (∀ w, w005837 p j ρ w) →
    (∀ σ : F →+* ℂ, 1 ≤ B * (p : ℝ) ^ 12 * max 1 ‖σ j‖ * ‖σ ρ‖) →
      w280357 j ≤ 2 / (p + 1) * ht j + C

def w992366 : Prop := w043450 → w630572

def w686042 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (v : HeightOneSpectrum (𝓞 F)), ∃ (w : HeightOneSpectrum (𝓞 L)) (e : ℕ), 0 < e ∧
      (∀ x : F, w698702 w (algebraMap F L x) = e * w698702 v x) ∧ (IsGalois F L → e ∣ finrank F L)

def w566477 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F)
    (L : IntermediateField F (AlgebraicClosure F)) (T : w316265 W),
    (∀ σ ∈ L.fixingSubgroup, w465311 W σ T = T) → T ∈ (Affine.Point.map (W' := W) L.val).range

def w852594 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (L : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    FiniteDimensional F L → IsGalois F L → ¬ p ∣ finrank F L →
    (∀ σ ∈ L.fixingSubgroup, ∀ T : w316265 W, p • T = 0 → w465311 W σ T = T) →
      ∀ v : HeightOneSpectrum (𝓞 F), w698702 v (w420111 W) < 0 → (p : ℤ) ∣ w698702 v (w420111 W) ∨
        -((p : ℤ) ^ 2 - 1) * w698702 v (w420111 W) ≤ 12 * w698702 v (p : F)

def w717131 : Prop :=
  w617619 → w686042 → w566477 → w959810 → w293809 → w852594

def w174838 : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j : F), p.Prime →
    (∀ v : HeightOneSpectrum (𝓞 F), w698702 v j < 0 → (p : ℤ) ∣ w698702 v j ∨
      -((p : ℤ) ^ 2 - 1) * w698702 v j ≤ 12 * w698702 v (p : F)) →
      w280357 j ≤ 1 / p * ht j + C

def w501344 : Prop := w043450 → w174838

def w512045 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ w316265 W), w900482 W p e →
      ∃ r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p), ∀ σ v,
        w465311 W σ (e v) = e ((r σ : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

def w956198 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (G : Type) [Group G]
    (r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* G) (S : Set (AlgebraicClosure F)),
    S.Finite → (∀ σ, r σ = 1 ↔ ∀ x ∈ S, σ x = x) →
      ∃ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L ∧ IsGalois F L ∧
        finrank F L = Nat.card r.range ∧ L.fixingSubgroup = r.ker

def w554691 : Prop := w512045 → w956198 → w352285

def w192177 : Prop :=
  ∀ a b : ℤ, b ≠ 0 → IsCoprime a b → log (w856042 b.natAbs) ≤ w280357 ((a : ℚ) / b) ∧
    ht ((a : ℚ) / b) ≤ log ((max |a| |b| : ℤ) : ℝ)

def w896398 : Prop := w192177 → w047325

end w387988
