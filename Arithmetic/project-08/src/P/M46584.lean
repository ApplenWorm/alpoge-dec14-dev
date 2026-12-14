module
public import P.M72964
public import P.M53530

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def w712922 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ) (e : (Fin 2 → ZMod p) →+ w316265 W)
    (f : (Fin 3 → ZMod p) → AlgebraicClosure F) (ζ : AlgebraicClosure F)
    (H : Subgroup SL(2, ZMod p)) (x : Fin 3 → ZMod p),
    W.Δ ≠ 0 → w336002 ≤ p → w629690 p n s k → w787283 n κ → w106290 ρ →
    w556194 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ → w900482 W p e →
    (∀ x, ι (f x) = μ ^ k * w349535 κ s τ x) → ι ζ = ZMod.stdAddChar (1 : ZMod p) →
    (∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)), σ ζ = ζ ^ t.val ∧
      (∀ a, w465311 W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1)) ∧
      ∀ x, ι (σ (f x)) = w849359 ρ g (fun y => ι (f y)) x) →
    (∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (g : SL(2, ZMod p)),
      (∀ a, w465311 W σ (e a) = e (a ᵥ* g.1)) → g ∈ H) →
    w547097 ρ H (w453003 κ τ) x ≠ 0 → w954865 W p k

def w249832 : Prop :=
  w308295 → w116401 → v287046 → w726007 → w712922

def w497323 : Prop := w996462 → w712922 → w776447

end w387988
