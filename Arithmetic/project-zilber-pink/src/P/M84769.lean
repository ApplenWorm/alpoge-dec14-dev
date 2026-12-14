module
public import P.M60445

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix

def w879438 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
      γ ∈ symplecticGroup (Fin g) ℤ → w823174 (M * N) γ → w137641 τ →
        w760747 M τ (w004090 γ τ) → w809394 M γ

def w028288 : Prop :=
  w805969 → w712227 → w879438

def w765251 : Prop :=
  ∀ g : ℕ, ∃ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ ∧
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      w004090 γ τ = τ → γ = 1 ∨ γ = -1

def w318402 : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), w004090 1 τ = τ

def w962391 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : w935068 g M), w137641 τ →
    Differentiable ℂ fun z => w304546 M τ z c

def w058097 : Prop :=
  ∀ (g K : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (κ : (Fin g → ℂ) → ℂ), 0 < K → w137641 τ →
    Differentiable ℂ κ → (∀ z, κ z ≠ 0) →
    (∀ p q : Fin g → ℤ, ∃ (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ (z + (K : ℂ) • w778996 τ p q) = Complex.exp (a ⬝ᵥ z + c) * κ z) →
    ∃ (Q : Matrix (Fin g) (Fin g) ℂ) (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ z = Complex.exp (z ⬝ᵥ Q *ᵥ z + a ⬝ᵥ z + c)

def w074888 : Prop :=
  ∀ (g N : ℕ) (τ τ' R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), 2 ≤ N → w137641 τ →
    w137641 τ' → (∀ z, w807951 N τ τ' z (R *ᵥ z + b)) →
      ∃ (A : Matrix (Fin g) (Fin g) ℂ) (l : Fin g → ℂ) (c : ℂ), ∀ z,
        w352600 N τ' (R *ᵥ z + b) = Complex.exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c) • w352600 N τ z

def w867701 : Prop :=
  w962391 → w343133 → w533293 → w940065 →
    w058097 → w074888

def w469769 : Prop :=
  w940065 → w343133 → w074888 → w364802

end w439130.w611278
