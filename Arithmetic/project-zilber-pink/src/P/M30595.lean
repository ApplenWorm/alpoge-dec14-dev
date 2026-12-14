import P.M04243
import P.M57602

set_option autoImplicit false
noncomputable section
namespace w174642
open Matrix w581521
open w810138 (w300491 v460876 w499241 w408147)

variable {n : ℕ} (L : w148367 n) (J₀ : Fin n → ℝ)

structure v748001 (g m : ℕ) where
  ρ : Fin n → v460876 g ℚ
  z : Fin m → v460876 g ℚ
  t : Fin m → ℝ
  τ₀ : w300491 g
  ind : LinearIndependent ℚ ρ
  lie : ∀ i j, ρ i * ρ j - ρ j * ρ i = ∑ k, (L.c i k j : ℚ) • ρ k
  w886904 : ∀ i, (ρ i)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * ρ i = 0
  w680848 : ∀ k, (z k)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * z k = 0
  w481399 : ∀ k, (∀ i, z k * ρ i = ρ i * z k) ∧ ∀ l, z k * z l = z l * z k
  mem : τ₀ ∈ w499241 g
  w040329 : w408147 τ₀ ((2 : ℝ) • ∑ i, J₀ i • (ρ i).map (Rat.cast : ℚ → ℝ) + ∑ k, t k • (z k).map (Rat.cast : ℚ → ℝ))

def w789668 : Prop :=
  ∀ (n : ℕ) (L : w148367 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ w715738 L →
    (∃ g m, Nonempty (v748001 L J₀ g m)) → v724242 L J₀ Γ → v006856 L J₀ Γ ∧
      (∀ V, w989219 L J₀ Γ V → {W | w061664 L J₀ Γ V W}.Finite) ∧ w912452 L J₀ Γ

end w174642
