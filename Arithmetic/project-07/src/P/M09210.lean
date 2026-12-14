module
public import P.M31420

@[expose] public section

namespace w439130.v262029.v131027

open w387988 Real Matrix UpperHalfPlane
open scoped MatrixGroups ModularForm

noncomputable def w721791 (M : ℕ) (r : ZMod M) (τ : ℂ) : ℂ :=
  ∑' m : ℤ, if (m : ZMod M) = r then Complex.exp (π * Complex.I * τ * m ^ 2 / M) else 0

def w351436 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), 20 ≤ p → w629690 p n s k →
    w787283 n κ → ∀ (τ : ℍ) (x : Fin 3 → ZMod p),
      ((fun τ => w349535 κ s τ x) ∣[(k : ℤ)] ModularGroup.T) τ = w341795 (x ⬝ᵥ x) * w349535 κ s τ x

def w871788 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), 20 ≤ p → (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) →
    w787283 n κ → ∀ x : Fin 3 → ZMod p, ∃ b : ℕ → ℤ,
      (∀ τ : ℍ, Summable (fun m => ‖(b m : ℂ) * Function.Periodic.qParam p τ ^ m‖) ∧
        HasSum (fun m => (b m : ℂ) * Function.Periodic.qParam p τ ^ m)
          (w453003 κ τ x / Function.Periodic.qParam (24 * p) τ ^ n)) ∧
      b 0 = ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), κ v

def w478369 : Prop :=
  ∃ c : ℕ → ℤ, c 0 = 1 ∧ ∀ q : ℂ, ‖q‖ < 1 →
    Summable (fun m => ‖(c m : ℂ) * q ^ m‖) ∧
      HasSum (fun m => (c m : ℂ) * q ^ m) (∏' m : ℕ, (1 - q ^ (m + 1)))

def w342660 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), 20 ≤ p → w629690 p n s k →
    w787283 n κ → ∀ x : Fin 3 → ZMod p, ∃ (a b : ℕ → ℤ), (∀ τ : ℍ,
      HasSum (fun m => (a m : ℂ) * Function.Periodic.qParam p τ ^ m) (w349535 κ s τ x) ∧
      HasSum (fun m => (b m : ℂ) * Function.Periodic.qParam p τ ^ m)
        (w453003 κ τ x / Function.Periodic.qParam (24 * p) τ ^ n)) ∧
      b 0 = ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), κ v

def w343133 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), 20 ≤ p → (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) →
    w787283 n κ → ∃ (x : Fin 3 → ZMod p) (τ : ℍ), w453003 κ τ x ≠ 0

def w637622 : Prop :=
  ∀ (M : ℕ) [NeZero M] (r : ZMod M) (τ : ℂ), 0 < τ.im →
    w721791 M r (-1 / τ) = (-Complex.I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt M : ℂ) *
      ∑ t : ZMod M, ZMod.stdAddChar (r * t) * w721791 M t τ

def w144466 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), (∀ v w, κ (v + 24 • w) = κ v) →
    ∀ (τ : ℍ) (x : Fin 3 → ZMod p), w453003 κ τ x = ∑ c : Fin 3 → ZMod (24 * p),
      if (fun i => ZMod.castHom (dvd_mul_left p 24) (ZMod p) (c i)) = x then
        κ (fun i => ((c i).val : ℤ)) * ∏ i, w721791 (24 * p) (c i) τ else 0

def w476612 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), 20 ≤ p → (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) →
    w787283 n κ → ∃ C : ℂ, ∀ (τ : ℍ) (x : Fin 3 → ZMod p),
      w453003 κ (ModularGroup.S • τ) x = C * (-Complex.I * τ) ^ (3 / 2 : ℂ) *
        ∑ y : Fin 3 → ZMod p, w341795 (-2 * (x ⬝ᵥ y)) * w453003 κ τ y

def w975396 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ), 20 ≤ p → w629690 p n s k →
    w787283 n κ → w106290 ρ → ∃ C : ℂ, ∀ (τ : ℍ) (x : Fin 3 → ZMod p),
      ((fun τ => w349535 κ s τ x) ∣[(k : ℤ)] ModularGroup.S) τ =
        C * w849359 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S)
          (w349535 κ s τ) x

def w801394 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g h : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ), w849359 ρ (g * h) φ = w849359 ρ g (w849359 ρ h φ)

def w970905 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (F : (Fin 3 → ZMod p) → ℍ → ℂ) (C : ℂ), (∃ x τ, F x τ ≠ 0) →
    (∀ x τ, (F x ∣[k] ModularGroup.T) τ =
      w849359 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T) (fun y => F y τ) x) →
    (∀ x τ, (F x ∣[k] ModularGroup.S) τ =
      C * w849359 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S) (fun y => F y τ) x) →
    ∀ (γ : SL(2, ℤ)) x τ, (F x ∣[k] γ) τ =
      w849359 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (fun y => F y τ) x

def w700115 : Prop :=
  w351436 → w975396 → w342660 → w343133 → w970905 → w308295

end w439130.v262029.v131027
