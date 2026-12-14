module
public import P.M53530
public import P.M09017

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

def w912838 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∃ e : (Fin 2 → ZMod p) → ModularForm (Gamma p) ((12 * (p - 1) : ℕ) : ℤ),
      (∀ a τ, a ≠ 0 → e a τ = ModularForm.discriminant τ ^ (p - 1) * w285655 τ a) ∧
      (∀ a (γ : SL(2, ℤ)), a ≠ 0 → ((e a : ℍ → ℂ) ∣[((12 * (p - 1) : ℕ) : ℤ)] γ) =
        e (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)) ∧
      (∀ a i, a ≠ 0 → (p : ℂ) ^ 12 * (qExpansion p (e a)).coeff i ∈ w012249 p) ∧
      ∀ a, a ≠ 0 → (qExpansion p (e a)).coeff 0 = if a 0 = 0 then ((p : ℂ) ^ 12)⁻¹ else 0

def w732023 : Prop := w040409 → w912838

def w840141 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : Fin 2 → ZMod p) (c : ZMod p)
    (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j x y : F) (τ : ℍ)
    (w : HeightOneSpectrum (𝓞 F)), 20 ≤ p → w629690 p n s k → w787283 n κ → w106290 ρ →
    c ≠ 0 → a ≠ 0 → b ≠ 0 → a ᵥ* J = c • a → b ᵥ* J = -c • b →
    (∀ γ : SL(2, ZMod p), ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0 →
      ∀ (K : Type) [Field K] (χ : w012249 p →+* K)
      (u : (Fin 3 → ZMod p) → w012249 p), χ p ≠ 0 →
      (∀ z, (u z : ℂ) = p ^ 6 * ∑ g ∈ S, w849359 ρ (g * γ) (fun y => (w267104 n κ y : ℂ)) z) →
        ∃ z, χ (u z) ≠ 0) →
    φ j * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 →
    φ x = w285655 τ a + w285655 τ b → φ y = w285655 τ a * w285655 τ b →
    1 < w.valuation F j → w.valuation F (p : F) = 1 → w.valuation F x < 1 →
    w.valuation F y < 1 → ∑ g ∈ S, w849359 ρ g (w453003 κ τ) ≠ 0

def w497738 : Prop :=
  w308295 → w116401 → w912838 → w007891 → w040409 →
    w237273 → w972354 → w495107 → w840141

def w013480 : Prop :=
  w840141 → w531076 → w308295 → w444259

end w387988
