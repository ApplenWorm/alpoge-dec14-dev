import P.M14332

set_option autoImplicit false
noncomputable section
namespace v805736.w693728
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℤ) (X : Set (Fin m → ℂ)) (Γ : Subgroup (GL (Fin m) ℤ))

def w747341 (z w : Fin m → ℂ) : ℂ := z ⬝ᵥ Q.map (Int.cast : ℤ → ℂ) *ᵥ w

def v501848 : Prop := ∃ (P : Matrix (Fin m) (Fin m) ℚ) (d : Fin m → ℚ), P.det ≠ 0 ∧
  Pᵀ * Q.map (Int.cast : ℤ → ℚ) * P = diagonal d ∧ ∀ i, if i.1 < 2 then d i < 0 else 0 < d i

def v439092 : Set (Fin m → ℂ) := {z | w747341 Q z z = 0 ∧ (w747341 Q z (star z)).re < 0}

def v481252 (γ : GL (Fin m) ℤ) (z : Fin m → ℂ) : Fin m → ℂ := γ.1.map (Int.cast : ℤ → ℂ) *ᵥ z

def w290682 (γ : GL (Fin m) ℤ) : Prop := γ.1ᵀ * Q * γ.1 = Q ∧ v481252 γ '' X = X

def v724242 : Prop :=
  (∀ γ ∈ Γ, w290682 Q X γ) ∧ ∃ F : Finset (GL (Fin m) ℤ), ∀ γ, w290682 Q X γ → ∃ γ' ∈ F, γ'⁻¹ * γ ∈ Γ

def v567216 : Prop :=
  (∀ γ ∈ Γ, w290682 Q X γ) ∧ ∃ N : ℕ, 0 < N ∧ ∀ γ, w290682 Q X γ → (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ

structure w232148 (k : ℕ) (F : (Fin m → ℂ) → ℂ) : Prop where
  holo : DifferentiableOn ℂ F X
  hom : ∀ t : ℂ, t ≠ 0 → ∀ z ∈ X, t ^ k * F (t • z) = F z
  inv : ∀ γ ∈ Γ, ∀ z ∈ X, F (v481252 γ z) = F z
  w127987 : ∃ (C : ℝ) (N : ℕ), ∀ z ∈ X, w747341 Q z (star z) = -1 → ‖F z‖ ≤ C * ‖z‖ ^ N

def w382262 : Set ((Fin m → ℂ) → ℂ) := {F | ∃ k, w232148 Q X Γ k F}

def w787870 (z : Fin m → ℂ) (A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  A.map ofReal *ᵥ z = I • z ∧ ∀ v : Fin m → ℝ, w747341 Q z (fun i => v i) = 0 → A *ᵥ v = 0

def v232593 (𝔨 : LieSubalgebra ℚ (Matrix (Fin m) (Fin m) ℚ)) : Set (Fin m → ℂ) :=
  {z ∈ X | ∃ A ∈ Submodule.span ℝ ((fun A : Matrix (Fin m) (Fin m) ℚ => A.map (Rat.cast : ℚ → ℝ)) ''
    (𝔨 : Set (Matrix (Fin m) (Fin m) ℚ))), w787870 Q z A}

def Eqv (z z' : Fin m → ℂ) : Prop := ∃ γ ∈ Γ, ∃ t : ℂ, t ≠ 0 ∧ z' = t • v481252 γ z

def w733592 (S : Set (Fin m → ℂ)) : Prop :=
  ∃ 𝔨, (v232593 Q X 𝔨).Nonempty ∧ S = v954721 (Eqv Γ) (v232593 Q X 𝔨)

def w789668 : Prop :=
  ∀ (n : ℕ) (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ), v501848 Q → ∀ z₀ ∈ v439092 Q, ∀ X, X = connectedComponentIn (v439092 Q) z₀ →
    ∀ Γ, v724242 Q X Γ → w924622 X (w382262 Q X Γ) (w733592 Q X Γ) (Eqv Γ) n

def w893287 : Prop :=
  ∀ (n : ℕ) (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ), v501848 Q → ∀ z₀ ∈ v439092 Q, ∀ X, X = connectedComponentIn (v439092 Q) z₀ →
    ∀ Γ, v567216 Q X Γ → w924622 X (w382262 Q X Γ) (w733592 Q X Γ) (Eqv Γ) n

end v805736.w693728
