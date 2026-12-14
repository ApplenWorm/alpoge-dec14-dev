module
public import Mathlib

@[expose] public section

open NumberField IsDedekindDomain Module WeierstrassCurve Height Matrix Real
open scoped Classical MatrixGroups

namespace w908563

def w403962 (A E : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 → logHeight₁ x ≤ 12 / 11 *
    (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
      log (Ideal.absNorm v.asIdeal)) +
    A * (log |(discr F : ℝ)| + finrank ℚ F * (1 + log (finrank ℚ F)) ^ E)

variable {F : Type} [Field F]

abbrev v819083 (W : WeierstrassCurve F) := (W.baseChange (AlgebraicClosure F)).toAffine.Point

noncomputable def v089970 (W : WeierstrassCurve F) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    v819083 W →+ v819083 W :=
  Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)

def w192991 (W : WeierstrassCurve F) : Prop :=
  ∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 → ∀ α : ℂ,
    (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n

def w524132 (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ v819083 W, Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
    ∀ g : SL(2, ZMod p), ∃ σ, ∀ v, v089970 W σ (e v) = e (g.1 *ᵥ v)

def v359527 (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ v819083 W, Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
    ∀ g : GL (Fin 2) (ZMod p), ∃ σ, ∀ v, v089970 W σ (e v) = e (g.1 *ᵥ v)

def v131027 (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ (e : (Fin 2 → ZMod p) →+ v819083 W) (φ : Matrix (Fin 2) (Fin 2) (ZMod p)), Function.Injective e ∧
    φ.trace = 0 ∧ φ.det ≠ 0 ∧ ∀ σ, ∃ M, (∀ v, v089970 W σ (e v) = e (M *ᵥ v)) ∧ (M * φ = φ * M ∨ M * φ = -(φ * M))

def v362696 (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ T : v819083 W, addOrderOf T = p ∧ ∀ σ, v089970 W σ T ∈ AddSubgroup.zmultiples T

def v419420 (c : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic], w192991 W → ∀ p : ℕ, p.Prime →
    (c * finrank ℚ F ^ 4 < p → w524132 W p ∧ (¬(p : ℤ) ∣ discr F → v359527 W p)) ∧
      (c * finrank ℚ F ^ 2 < p → (w524132 W p ∨ v362696 W p) ∧ ¬v131027 W p)

def v352836 : Prop := ∀ A E : ℕ, w403962 A E → v419420 ((A + E + 10 ^ 80) ^ (10 ^ 10 * (E + 4)))

end w908563
