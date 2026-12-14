module
public import P.M03204

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def w318388 {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (P : Subgroup SL(2, ZMod p) → Prop) : Prop :=
  ∀ e : (Fin 2 → ZMod p) →+ w316265 W, w900482 W p e → ∃ H, P H ∧
    ∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (g : SL(2, ZMod p)),
      (∀ a, w465311 W σ (e a) = e (a ᵥ* g.1)) → g ∈ H

def w141804 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (P : Subgroup SL(2, ZMod p) → Prop), W.Δ ≠ 0 → 2 ^ 2 ^ 20 ≤ p → w629690 p n s k →
    w787283 n κ → w106290 ρ → w318388 W p P →
    (∀ H (M : GL (Fin 2) (ZMod p)), P H → ∃ H', P H' ∧
      ∀ g : SL(2, ZMod p), g ∈ H' ↔ ∃ h ∈ H, g.1 = M.1 * h.1 * M⁻¹.1) →
    (∀ H, P H → ∀ (φ : F →+* ℂ) (τ : ℍ) (w : HeightOneSpectrum (𝓞 F)),
      φ (w420111 W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 →
        1 < w.valuation F (w420111 W) → w.valuation F (p : F) = 1 →
          w547097 ρ H (w453003 κ τ) ≠ 0) →
    (∀ H, P H → ∀ (φ : F →+* ℂ) (τ : ℍ),
      φ (w420111 W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 → τ ∈ ModularGroup.fd →
        log p ^ 20 ≤ τ.im → w547097 ρ H (w453003 κ τ) ≠ 0) →
    (∀ w : HeightOneSpectrum (𝓞 F), w.valuation F (p : F) < 1 →
      -(p ^ 2 - 1) * w698702 w (w420111 W) ≤ 12 * w698702 w (p : F)) →
      ht (w420111 W) ≤ log p ^ 21 ∨ w954865 W p k

def w323079 : Prop :=
  w308295 → w116401 → v287046 → w726007 → w956258 → w141804

def w883756 : Prop :=
  w447816 → w884543 → w308295 → w141804 → w760664 → w112098 → w185614 →
    w249815

end w387988
