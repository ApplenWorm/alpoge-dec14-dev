import P.M37478

set_option autoImplicit false
noncomputable section
namespace w581521
open Matrix

variable (ℓ : ℕ) [Fact ℓ.Prime]

def w977758 {n : ℕ} (u : ℕ → w427199 n ℤ) (g : w427199 n ℚ_[ℓ]) : Prop := ∀ (j : ℕ) i k, ‖g i k - u (ℓ ^ j) i k‖ ≤ (ℓ : ℝ) ^ (-(j : ℤ))

def w063846.v410370.w687699 {D : w063846} (C : D.v410370) (s : Finset ℂ) (y : w295602 D.n ℝ) : Set (w427199 D.n ℚ_[ℓ]) :=
  {g | ∃ σ u, (∀ z ∈ s, σ z = z) ∧ C.w180751 σ y y u ∧ w977758 ℓ u g}

def v240138 {n : ℕ} {K : Type} [Field K] (H : Set (w427199 n K)) (W : Submodule K (w295602 n K)) : Prop := ∀ g ∈ H, ∀ w ∈ W, g *ᵥ w ∈ W

def w739229 : Prop := Nonempty w911996 ∧ ∀ (S : w911996) (D : w063846) (ℓ : ℕ) [Fact ℓ.Prime], ∀ y ∈ D.X,
  (∃ s : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∃! g, ∃ u, (S.C D).w180751 σ y y u ∧ w977758 ℓ u g) ∧ ∀ s,
    (∀ a, (∀ g ∈ (S.C D).w687699 ℓ s y, g *ᵥ a = a) ↔
      a ∈ Submodule.span ℚ_[ℓ] ((fun b i => (b i : ℚ_[ℓ])) '' {b : w295602 D.n ℚ | ad D.L ℝ y *ᵥ w729349 b = 0})) ∧
    ∀ W, v240138 ((S.C D).w687699 ℓ s y) W → ∃ W', IsCompl W W' ∧ v240138 ((S.C D).w687699 ℓ s y) W'

end w581521
