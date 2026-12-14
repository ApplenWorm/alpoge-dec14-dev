import P.M76228

set_option autoImplicit false
noncomputable section
namespace w399838
open w581521 Matrix

variable {n : ℕ} (L : w148367 n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → w196953 L J₀ → ℂ)

def w610521 (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Prop :=
  IsLeast {U | (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧ J ∈ v232593 L J₀ U} U

def Over (K : IntermediateField ℚ ℂ) (J : Fin n → ℝ) : Prop :=
  J ∈ v202846 L J₀ ∧ ∀ x ∈ v439092 L J₀ θ {J}, ∀ i j, x i / x j ∈ K

def w726491 (M : ℕ) (ζ : ℂ) (κ : ℕ) : Prop :=
  ∀ D K, v715206 D K → ζ ∈ K → ∀ J, Over L J₀ θ K J →
    (∃ γ ∈ w499190 L J₀ M, ∃ A : Set (Fin n → ℤ), (∀ a ∈ A, ∀ i, |a i| ≤ (κ * D) ^ κ) ∧
      w610521 L J₀ (Submodule.span ℚ ((fun (a : Fin n → ℤ) i => (a i : ℚ)) '' A)) (v089970 γ J)) ∧
    ∀ U (φ : Matrix (Fin n) (Fin n) ℚ), w610521 L J₀ U J → (∀ x ∈ U, ∀ y ∈ U, φ *ᵥ (ad L ℚ x *ᵥ y) = ad L ℚ (φ *ᵥ x) *ᵥ (φ *ᵥ y)) →
      Over L J₀ θ K (φ.map (Rat.cast : ℚ → ℝ) *ᵥ J) → ∃ N : ℕ, 0 < N ∧ N ≤ (κ * D) ^ κ ∧ ∀ a : Fin n → ℤ,
        (fun i => (a i : ℚ)) ∈ U → ∃ b : Fin n → ℤ, ((N : ℚ) • φ *ᵥ fun i => (a i : ℚ)) = fun i => (b i : ℚ)

def v227629 : Prop := v783589 fun L J₀ M s => ∃ (r : ℕ) (θ : Fin r → w196953 L J₀ → ℂ), ∃ ζ,
  v827334 L J₀ θ M (w927159 s) ζ ∧ w726491 L J₀ θ M ζ (w927159 s)

end w399838
