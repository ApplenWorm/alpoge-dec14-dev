import Mathlib

noncomputable section
namespace w810138
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev w300491 (g : ℕ) := Matrix (Fin g) (Fin g) ℂ
abbrev v460876 (g : ℕ) (R : Type) := Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R
abbrev w467740 (g : ℕ) := symplecticGroup (Fin g) ℤ

variable {g : ℕ}

def w499241 (g : ℕ) : Set (w300491 g) := {τ | τ.IsSymm ∧ (τ.map im).PosDef}

def den (γ : v460876 g ℤ) (τ : w300491 g) : w300491 g :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂

def v089970 (γ : v460876 g ℤ) (τ : w300491 g) : w300491 g :=
  ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) * (den γ τ)⁻¹

structure w232148 (Γ : Subgroup (w467740 g)) (k : ℕ) (f : w300491 g → ℂ) : Prop where
  holo : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) {τ | Matrix.of τ ∈ w499241 g}
  inv : ∀ γ ∈ Γ, ∀ τ ∈ w499241 g, f (v089970 γ.1 τ) = (den γ.1 τ).det ^ k * f τ
  bdd : ∀ (γ : w467740 g) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ w499241 g,
    (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef →
      ‖f (v089970 γ.1 τ)‖ ≤ C * ‖(den γ.1 τ).det‖ ^ k

def w382262 (Γ : Subgroup (w467740 g)) : Set (w300491 g → ℂ) := {f | ∃ k, w232148 Γ k f}

section
variable (𝓕 : Set (w300491 g → ℂ)) (Γ : Subgroup (w467740 g))

def v556251 (W : Set (w300491 g)) : Prop := ∃ T ⊆ 𝓕, W = {τ ∈ w499241 g | ∀ f ∈ T, f τ = 0}

def w989219 (W : Set (w300491 g)) : Prop :=
  v556251 𝓕 W ∧ W.Nonempty ∧ ∀ A B, v556251 𝓕 A → v556251 𝓕 B → W ⊆ A ∪ B → W ⊆ A ∨ W ⊆ B

def v043199 (W : Set (w300491 g)) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set (w300491 g), StrictMono c ∧ ∀ i, w989219 𝓕 (c i) ∧ c i ⊆ W}

def dim (W : Set (w300491 g)) : ℕ := sSup (v043199 𝓕 W)

def w408147 (τ : w300491 g) (J : v460876 g ℝ) : Prop :=
  J.map ofReal * fromRows τ (1 : w300491 g) = I • fromRows τ (1 : w300491 g)

def w600514 (U : Set (v460876 g ℚ)) : Submodule ℝ (v460876 g ℝ) :=
  Submodule.span ℝ ((fun A : v460876 g ℚ => A.map (Rat.cast : ℚ → ℝ)) '' U)

def v232593 (𝔥 : LieSubalgebra ℚ (v460876 g ℚ)) : Set (w300491 g) :=
  {τ ∈ w499241 g | ∃ J ∈ w600514 (𝔥 : Set (v460876 g ℚ)), w408147 τ J}

def w733592 (S : Set (w300491 g)) : Prop :=
  ∃ 𝔥, (v232593 𝔥).Nonempty ∧ S = {τ | ∃ γ ∈ Γ, ∃ τ' ∈ v232593 𝔥, τ = v089970 γ.1 τ'}

def w316019 (W : Set (w300491 g)) : ℤ :=
  (sInf {n | ∃ S, w733592 Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} : ℕ) - (dim 𝓕 W : ℤ)

def w061664 (V W : Set (w300491 g)) : Prop :=
  w989219 𝓕 W ∧ W ⊆ V ∧
    ∀ W', w989219 𝓕 W' → W ⊂ W' → W' ⊆ V → w316019 𝓕 Γ W < w316019 𝓕 Γ W'

def w018698 (S V W : Set (w300491 g)) : Prop :=
  ∃ T, w733592 Γ T ∧ T ⊆ S ∧ Maximal (fun Y => w989219 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim 𝓕 V + dim 𝓕 T < dim 𝓕 W + dim 𝓕 S

def w485932 : Prop := ∀ V, w989219 𝓕 V → {W | w061664 𝓕 Γ V W}.Finite

def w912452 : Prop :=
  ∀ S V, w733592 Γ S → w989219 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set (w300491 g)), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, w018698 𝓕 Γ S V Q) ∧ ∀ W, w018698 𝓕 Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def v006856 : Prop :=
  (∀ τ ∈ w499241 g, w989219 𝓕 {τ' | ∃ γ ∈ Γ, τ' = v089970 γ.1 τ}) ∧
  (∀ S, w733592 Γ S → w989219 𝓕 S) ∧
  IsGreatest (v043199 𝓕 (w499241 g)) (g * (g + 1) / 2) ∧
  ∀ W, w989219 𝓕 W → ∃ S, IsLeast {S | w733592 Γ S ∧ W ⊆ S} S

end

def v567216 (Γ : Subgroup (w467740 g)) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ γ : w467740 g, (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ

def w789668 : Prop :=
  ∀ (g : ℕ) (Γ : Subgroup (w467740 g)), v567216 Γ →
    v006856 (w382262 Γ) Γ ∧ w485932 (w382262 Γ) Γ ∧ w912452 (w382262 Γ) Γ

def w449951 : Prop :=
  ∀ (g : ℕ) (Γ : Subgroup (w467740 g)), v567216 Γ → v006856 (w382262 Γ) Γ ∧
    ∀ V, w989219 (w382262 Γ) V → dim (w382262 Γ) V = 1 → {W | w061664 (w382262 Γ) Γ V W}.Finite

end w810138
