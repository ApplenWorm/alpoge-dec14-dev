module
public import P.M03204

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

variable {p : ℕ} [Fact p.Prime]

noncomputable def w267104 (n : ℕ) (κ : (Fin 3 → ℤ) → ℤ) (x : Fin 3 → ZMod p) : ℤ :=
  ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), κ v

def w498533 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j : F) (τ : ℍ)
    (w : HeightOneSpectrum (𝓞 F)), 20 ≤ p → w629690 p n s k → w787283 n κ → w106290 ρ →
    (∀ (γ : SL(2, ZMod p)) (K : Type) [Field K] (χ : w012249 p →+* K)
      (u : (Fin 3 → ZMod p) → w012249 p), χ p ≠ 0 →
      (∀ x, (u x : ℂ) = p ^ 6 * ∑ g ∈ S, w849359 ρ (g * γ) (fun y => (w267104 n κ y : ℂ)) x) →
        ∃ x, χ (u x) ≠ 0) →
    φ j * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 → 1 < w.valuation F j →
    w.valuation F (p : F) = 1 → ∑ g ∈ S, w849359 ρ g (w453003 κ τ) ≠ 0

def w272442 : Prop := w308295 → w116401 → w498533

def w228263 : Prop :=
  w498533 → w994676 → w308295 → w760664

def w318538 : Prop := w498533 → w082890 → w308295 → w258239

end w387988
