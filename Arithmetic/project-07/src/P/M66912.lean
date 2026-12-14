module
public import P.M94702

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section w262670

variable {F : Type} [Field F] [NumberField F]

def w498787 (M p : ℕ) (j : F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | w698702 v (6 * p : F) = 0 ∧
    ((0 < -w698702 v j ∧ -w698702 v j < M) ∨ (0 < w698702 v j ∧ ¬ (3 : ℤ) ∣ w698702 v j) ∨
      (0 < w698702 v (j - 1728) ∧ ¬ (2 : ℤ) ∣ w698702 v (j - 1728)))}

variable {L : Type} [Field L] [NumberField L] [Algebra F L]

def w262961 (w : HeightOneSpectrum (𝓞 L)) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal

noncomputable def w191320 (w : HeightOneSpectrum (𝓞 L)) : ℕ :=
  w.asIdeal.ramificationIdx (𝓞 F)

def w432164 (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[F] L) : Prop :=
  ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1

end w262670

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

open Classical in
def w384601 {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (σ : L ≃ₐ[F] L)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (e v) = e (M.mulVec v)

open Classical in
def w042623 {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) :
    Subgroup (GL (Fin 2) (ZMod p)) :=
  Subgroup.closure {g | ∃ σ : L ≃ₐ[F] L, w384601 e σ (g : Matrix (Fin 2) (Fin 2) (ZMod p))}

end Torsion

open Classical in
structure w478571 (F L : Type) [Field F] [Field L] [Algebra F L] (W : WeierstrassCurve F) (p : ℕ)
    (ι : L →+* ℂ) (ζ : L) where
  e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point
  w792893 : Function.Injective e
  w634639 : ∀ T, p • T = 0 → T ∈ e.range
  τ : ℍ
  lattice : ∃ Λ : PeriodPair, w266749 (W.map (ι.comp (algebraMap F L))) Λ ∧
    (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v, v ≠ 0 → ι ((e v).xRep 0) =
      Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) - ι (algebraMap F L W.b₂) / 12
  cyclotomic : ∀ (σ : L ≃ₐ[F] L) (M : Matrix (Fin 2) (Fin 2) (ZMod p)),
    w384601 e σ M → σ ζ = ζ ^ M.det.val

def v463674 {p : ℕ} (ψ M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  ψ * M₁ = M₂ * ψ ∨ (M₁ = M₂ ∧ ∃ c : ZMod p,
    M₁ * ((2 : ZMod p) • ψ - ψ.trace • 1) = c • (((2 : ZMod p) • ψ - ψ.trace • 1) * M₁))

def w215426 {F : Type} [Field F] [NumberField F] (M p : ℕ) (j₁ j₂ : F) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  {v | w698702 v (6 * p : F) = 0 ∧ -(M : ℤ) < w698702 v j₁ ∧ -(M : ℤ) < w698702 v j₂ ∧
    (w475894 v j₁ ∨ w475894 v j₂)}

noncomputable def w541662 (p : ℕ) : ℝ := ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ / 3

noncomputable def w565808 (p : ℕ) : ℝ := (p : ℝ) ^ (1 / 2 : ℝ) / 10

end w387988
