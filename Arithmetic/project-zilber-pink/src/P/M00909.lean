import P.M04243
import P.M14332

set_option autoImplicit false
noncomputable section
namespace v805736
open Matrix Complex v805736.w693728
open w810138 (w300491 v460876 w467740 v089970 den w408147 w600514 v232593)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def v609327 {A G : Type} [Group G] (a : G → A → A) (Γ : Subgroup G) (W : Set A) : Set A :=
  {τ | ∃ γ ∈ Γ, ∃ τ' ∈ W, τ = a γ τ'}

variable {g : ℕ}

def w750543 (D : Set (w300491 g)) (f : w300491 g → ℂ) : Prop :=
  DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) {τ | Matrix.of τ ∈ D}

def w536022 (𝔥 : LieSubalgebra ℚ (v460876 g ℚ)) (u : v460876 g ℝ) : Prop :=
  ∀ A ∈ 𝔥, ∃ B ∈ 𝔥, u * A.map (Rat.cast : ℚ → ℝ) = B.map (Rat.cast : ℚ → ℝ) * u

section
variable (𝔥 : LieSubalgebra ℚ (v460876 g ℚ)) {G : Type} [Group G] (a : G → w300491 g → w300491 g) (j : G → w300491 g → ℂ) (w : ℕ)

def v208099 (γ : G) (δ : w467740 g) : Prop := ∀ τ ∈ v232593 𝔥, a γ τ = v089970 δ.1 τ ∧ j γ τ = (den δ.1 τ).det ^ w

structure w194980 : Prop where
  sp : ∀ A ∈ 𝔥, Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A = 0
  ne : (v232593 𝔥).Nonempty
  pos : 0 < w
  mul : ∀ τ ∈ v232593 𝔥, a 1 τ = τ ∧ ∀ γ, a γ τ ∈ v232593 𝔥 ∧
    ∀ δ, a (δ * γ) τ = a δ (a γ τ) ∧ j (δ * γ) τ = j δ (a γ τ) * j γ τ
  w499379 : ∀ γ, w750543 (v232593 𝔥) (j γ) ∧ ∀ p q, w750543 (v232593 𝔥) fun τ => a γ τ p q
  rat : ∀ γ, ∃ (φ : 𝔥 ≃ₗ⁅ℚ⁆ 𝔥) (ψ : v460876 g ℝ →ₗ[ℝ] v460876 g ℝ),
    (∀ A : 𝔥, ψ (A.1.map (Rat.cast : ℚ → ℝ)) = (φ A).1.map (Rat.cast : ℚ → ℝ)) ∧
      ∀ τ ∈ v232593 𝔥, ∀ Y, w408147 τ Y → w408147 (a γ τ) (ψ Y)
  w317477 : ∀ γ, ∀ τ ∈ v232593 𝔥, ‖j γ τ‖ ^ 2 * ((a γ τ).map im).det ^ w = (τ.map im).det ^ w
  arith : ∃ (G₀ : Subgroup G) (N : ℕ), G₀.Normal ∧ G₀.FiniteIndex ∧ 0 < N ∧ (∀ γ ∈ G₀, ∃ δ, v208099 𝔥 a j w γ δ) ∧
    ∀ δ : w467740 g, (∀ p q, (N : ℤ) ∣ (δ.1 - 1) p q) → w536022 𝔥 (δ.1.map (Int.cast : ℤ → ℝ)) → ∃ γ ∈ G₀, v208099 𝔥 a j w γ δ

structure w232148 (Γ : Subgroup G) (k : ℕ) (f : w300491 g → ℂ) : Prop where
  holo : w750543 (v232593 𝔥) f
  inv : ∀ γ ∈ Γ, ∀ τ ∈ v232593 𝔥, f (a γ τ) = j γ τ ^ k * f τ
  w609506 : ∃ (C : ℝ) (n : ℕ), ∀ τ ∈ v232593 𝔥, ∀ Y, w408147 τ Y →
    ‖f τ‖ ^ 2 * (τ.map im).det ^ (w * k) ≤ C * (1 + (Yᵀ * Y).trace) ^ n

def w382262 (Γ : Subgroup G) : Set (w300491 g → ℂ) := {f | ∃ k, w232148 𝔥 a j w Γ k f}

def w733592 (Γ : Subgroup G) (S : Set (w300491 g)) : Prop := ∃ 𝔨 ≤ 𝔥, (v232593 𝔨).Nonempty ∧ S = v609327 a Γ (v232593 𝔨)

end

def v690086 : Prop := ∀ (g : ℕ) (𝔥 : LieSubalgebra ℚ (v460876 g ℚ)) (G : Type) [Group G] (a : G → w300491 g → w300491 g)
  (j : G → w300491 g → ℂ) (w : ℕ), w194980 𝔥 a j w → ∀ τ ∈ v232593 𝔥, ∀ Y, w408147 τ Y →
    w924622 (v232593 𝔥) (w382262 𝔥 a j w ⊤) (w733592 𝔥 a ⊤) (fun p q => ∃ γ, q = a γ p)
      (Module.finrank ℝ ↥(w600514 (𝔥 : Set (v460876 g ℚ)) ⊓
        LinearMap.ker (LinearMap.mulLeft ℝ Y + LinearMap.mulRight ℝ Y)) / 2)

def w955545 (u : v460876 g ℝ) (τ : w300491 g) : w300491 g := (u.map ofReal).toBlocks₂₁ * τ + (u.map ofReal).toBlocks₂₂
def w399316 (u : v460876 g ℝ) (τ : w300491 g) : w300491 g := ((u.map ofReal).toBlocks₁₁ * τ + (u.map ofReal).toBlocks₁₂) * (w955545 u τ)⁻¹

def w402773 : Prop := ∀ (g : ℕ) (𝔥 : LieSubalgebra ℚ (v460876 g ℚ)) (Γ : Subgroup (symplecticGroup (Fin g) ℝ)),
  (∀ A ∈ 𝔥, Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A = 0) → (v232593 𝔥).Nonempty → (∀ u ∈ Γ, w536022 𝔥 u.1) →
  (∃ F : Finset Γ, ∀ u : Γ, ∃ v ∈ F, ∃ δ : w467740 g, (u * v⁻¹).1.1 = δ.1.map (Int.cast : ℤ → ℝ)) →
  (∃ N : ℕ, 0 < N ∧ ∀ δ : w467740 g, (∀ p q, (N : ℤ) ∣ (δ.1 - 1) p q) → w536022 𝔥 (δ.1.map (Int.cast : ℤ → ℝ)) →
    ∃ u : Γ, u.1.1 = δ.1.map (Int.cast : ℤ → ℝ)) →
  w194980 𝔥 (fun u : Γ => w399316 u.1.1) (fun u τ => (w955545 u.1.1 τ).det) 1

def w789668 : Prop := v690086 ∧ w402773

end v805736
