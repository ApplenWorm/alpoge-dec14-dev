module
public import P.M22951

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

variable {p : ℕ} [Fact p.Prime]

def w761531 (H : Subgroup SL(2, ZMod p)) : Prop :=
  (-1 : SL(2, ZMod p)) ∈ H ∧ Nat.card H ≤ 120 ∧
    ∀ g ∈ H, ∃ n ∈ Finset.Icc 1 5, g ^ n = 1 ∨ g ^ n = -1

noncomputable def w547097 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (H : Subgroup SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) : (Fin 3 → ZMod p) → ℂ :=
  ∑ g ∈ Finset.univ.filter (· ∈ H), w849359 ρ g φ

def w345614 {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (e : (Fin 2 → ZMod p) →+ w316265 W) (G : Subgroup (GL (Fin 2) (ZMod p))),
    w900482 W p e ∧ (∀ σ, ∃ g ∈ G, ∀ v, w465311 W σ (e v) = e (g.1 *ᵥ v)) ∧
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) ∧
    ∀ g ∈ G, ∃ n ∈ Finset.Icc 1 5, g ^ n ∈ Subgroup.center (GL (Fin 2) (ZMod p))

def w994676 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K)
    (H : Subgroup SL(2, ZMod p))
    (s : Finset SL(2, ZMod p)) (V Z : Finset (Fin 3 → ZMod p)) (ν : ZMod p)
    (c : SL(2, ZMod p) → (Fin 3 → ZMod p) → K), ψ ≠ 1 → w854032 ≤ p → w761531 H →
    (∀ g ∈ s, g ∈ H) → s.Nonempty → (∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) →
    V.Nonempty → V.card ≤ 36 → ν ≠ 0 → (∀ v ∈ V, v ⬝ᵥ v = ν) → Z.card ≤ 5000 →
    (∀ g ∈ s, ∀ v ∈ V, c g v ≠ 0) → ∃ x ∉ Z,
      ∑ g ∈ s, ∑ v ∈ V, c g v * ψ ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ v)) / g 1 0) ≠ 0

def w487194 : Prop := w026628 → w994676

def w760664 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (H : Subgroup SL(2, ZMod p)) (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j : F)
    (τ : ℍ) (w : HeightOneSpectrum (𝓞 F)), w854032 ≤ p → w629690 p n s k →
    w787283 n κ → w106290 ρ → w761531 H →
    φ j * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 → 1 < w.valuation F j →
    w.valuation F (p : F) = 1 → w547097 ρ H (w453003 κ τ) ≠ 0

def w283724 : Prop :=
  w994676 → w308295 → w116401 → w760664

def w112098 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 F)), W.Δ ≠ 0 → 20 ≤ p → 120 * finrank ℚ F + 1 < p →
    w345614 W p → w.valuation F (p : F) < 1 →
      -(p ^ 2 - 1) * w698702 w (w420111 W) ≤ 12 * w698702 w (p : F)

def w127095 : Prop :=
  w419614 → w954536 → w293809 → w956258 → w447816 → w884543 →
    w726007 → w112098

def w185614 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (H : Subgroup SL(2, ZMod p)) (τ : ℍ), w854032 ≤ p →
    n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 → w787283 n κ → w106290 ρ → ρ (-1) * ρ (-1) = 1 →
    w849359 ρ (-1) (w453003 κ τ) = w453003 κ τ → w761531 H →
    τ ∈ ModularGroup.fd → log p ^ 20 ≤ τ.im → w547097 ρ H (w453003 κ τ) ≠ 0

def w296313 : Prop := w412508 → w185614

def w961880 : Prop :=
  w447816 → w884543 → w308295 → w116401 → v287046 → w726007 →
    w956258 → w760664 → w112098 → w185614 →
      w249815

end w387988
