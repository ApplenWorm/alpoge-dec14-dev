module
public import P.M53530

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

noncomputable def w734033 (L : PeriodPair) (p : ℕ) (a : Fin 2 → ZMod p) : ℂ :=
  (((a 0).val : ℂ) * L.ω₁ + ((a 1).val : ℂ) * L.ω₂) / p

def w123001 : Prop :=
  ∀ (τ : ℍ) (μ : ℂ) (L : PeriodPair), μ ≠ 0 → L.ω₁ = 2 * π / μ * τ → L.ω₂ = 2 * π / μ →
    L.g₂ = μ ^ 4 * ModularForm.E₄ τ / 12 ∧ L.g₃ = μ ^ 6 * ModularForm.E₆ τ / 216

def w472299 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (p : ℕ) [Fact p.Prime] (τ : ℍ) (μ : ℂ) (L : PeriodPair)
    (a : Fin 2 → ZMod p) (X : ℕ → ℂ), 3 ≤ p → w556194 W.c₄ W.c₆ τ μ → L.ω₁ = 2 * π / μ * τ →
    L.ω₂ = 2 * π / μ → a ≠ 0 →
    (∀ k ∈ Finset.Ico 1 p, X k = L.weierstrassP (w734033 L p (k • a)) - W.b₂ / 12) →
      (∏ k ∈ Finset.Ico 1 p, w526547 W (X k)) ^ 2 / W.Δ ^ (p - 1) = w285655 τ a

def w018620 : Prop := w281037 → w123001 → w472299

def w123152 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ) (L : PeriodPair), W.Δ ≠ 0 → 3 ≤ p →
    w556194 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ → L.ω₁ = 2 * π / μ * τ →
    L.ω₂ = 2 * π / μ → ∃ e, w900482 W p e ∧ ∀ a, a ≠ 0 →
      ι ((e a).xRep 0) = L.weierstrassP (w734033 L p a) - ι (algebraMap F _ W.b₂) / 12 ∧
        L.derivWeierstrassP (w734033 L p a) ≠ 0

def w267057 : Prop := w293809 → w113605 → w123001 → w123152

def w798008 : Prop :=
  ∀ (K : Type) [Field K] (ι : K →+* ℂ) (σ : K ≃+* K), ∃ σ' : ℂ ≃+* ℂ, ∀ x, σ' (ι x) = ι (σ x)

def w488245 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (ι : K →+* ℂ) (w : ℂ) (S : Finset ℂ),
    (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) → σ w ∈ S) → ∃ y, ι y = w

def w379039 : Prop := w798008 → w488245

def w991238 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ),
    20 ≤ p → w629690 p n s k → w787283 n κ → w106290 ρ →
      ∃ g : (Fin 3 → ZMod p) → ModularForm (Gamma p) k, (∀ x τ, g x τ = w349535 κ s τ x) ∧
        ∀ x m, ∃ c : ℤ, (qExpansion p (g x)).coeff m = c

def w198380 : Prop := w308295 → w991238

def w671529 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ) (μ : ℂ) (L : PeriodPair)
    (g₃ : (Fin 2 → ZMod p) → ModularForm (Gamma p) 3) (w715606 : (Fin 2 → ZMod p) → ModularForm (Gamma p) 5),
    3 ≤ p → μ ≠ 0 → L.ω₁ = 2 * π / μ * τ → L.ω₂ = 2 * π / μ →
    (∀ a τ', (2 * π * Complex.I) ^ 3 * g₃ a τ' = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand 3 v τ' else 0) →
    (∀ a τ', (2 * π * Complex.I) ^ 5 * w715606 a τ' = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand 5 v τ' else 0) →
      (∀ a (γ : SL(2, ℤ)), (g₃ a : ℍ → ℂ) ∣[(3 : ℤ)] γ =
        g₃ (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)) ∧
      (∀ a (γ : SL(2, ℤ)), (w715606 a : ℍ → ℂ) ∣[(5 : ℤ)] γ =
        w715606 (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)) ∧
      ∀ a, a ≠ 0 →
        L.derivWeierstrassP (w734033 L p a) = 2 * Complex.I * p ^ 3 * μ ^ 3 * g₃ a τ ∧
          L.weierstrassP (w734033 L p a) * g₃ a τ = -(p ^ 2 * μ ^ 2 * w715606 a τ)

def w625029 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ), W.Δ ≠ 0 → 20 ≤ p → w629690 p n s k →
    w787283 n κ → w106290 ρ → w556194 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
      ∃ (e : (Fin 2 → ZMod p) →+ w316265 W) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
        (ζ : AlgebraicClosure F), w900482 W p e ∧ (∀ x, ι (f x) = μ ^ k * w349535 κ s τ x) ∧
        ι ζ = ZMod.stdAddChar (1 : ZMod p) ∧ (∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)),
          σ ζ = ζ ^ t.val ∧ (∀ a, w465311 W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1)) ∧
          ∀ x, ι (σ (f x)) = w849359 ρ g (fun y => ι (f y)) x) ∧
        ∀ L : PeriodPair, L.ω₁ = 2 * π / μ * τ → L.ω₂ = 2 * π / μ → ∀ a, a ≠ 0 →
          ι ((e a).xRep 0) = L.weierstrassP (w734033 L p a) - ι (algebraMap F _ W.b₂) / 12

def w586327 : Prop :=
  v287046 → w334250 → w308295 → w991238 → w123152 →
    w798008 → w488245 → w671529 → w625029

def w878367 : Prop :=
  v287046 → w334250 → w308295 → w113605 → w293809 → w625029

def w843760 : Prop :=
  w625029 → w472299 → w996462

def w320063 : Prop := w625029 → w956258

def w029016 : Prop :=
  w878367 → w018620 → w123001 → w843760 →
    w396515

end w387988
