import P.M64548

set_option autoImplicit false

noncomputable section
namespace w810138.w527224
open Matrix
variable {g : ℕ}

abbrev v574918 (g : ℕ) := w613553 g → ℤ
def v657442 (a b : v574918 g) : ℤ := a ⬝ᵥ J (Fin g) ℤ *ᵥ b
def v229546 (m : w613553 g → Fin 2) : v574918 g := fun i => ((m i : ℕ) : ℤ)
def v458770 (n : v574918 g) : ℤ := ∑ j, n (.inl j) * n (.inr j)

structure w911996 {F : Type} [CommRing F] (h : ℤ) (ζ : ℤ → F) (u : v574918 g → F) : Prop where
  z0 : ζ 0 = 1
  w647501 : ∀ a b, ζ (a + b) = ζ a * ζ b
  w464576 : ζ (4 * h ^ 2) = -1
  even : ∀ a, u (-a) = u a
  w443008 : ∀ a n, u (a + (2 * h) • n) = ζ (4 * h ^ 2 * v458770 n + 2 * h * v657442 n a) * u a
  w404077 : ∃ s : (w613553 g → Fin 2) → ℤ, ∀ a b c d y : v574918 g, a + b + c + d + (2 : ℤ) • y = 0 →
    2 ^ g * (u a * u b * u c * u d) = ∑ m : w613553 g → Fin 2, ζ (4 * h ^ 2 * s m + 2 * h * v657442 y (v229546 m)) *
      (u (a + y + h • v229546 m) * u (b + y + h • v229546 m) * u (c + y + h • v229546 m) * u (d + y + h • v229546 m))
def w070671 {F : Type} [CommRing F] (h : ℤ) (u : v574918 g → F) : Prop := ∀ a, ∃ m : v574918 g, u (a + h • m) ≠ 0
def v785893 {F : Type} [CommRing F] (l : ℤ) (ζ : ℤ → F) : Prop := ∀ n : ℤ, ζ (32 * l * n) = 1 → l ∣ n
def w977481 (h : ℕ) (n : ℤ) : ℂ := ex (n / (8 * h ^ 2))
def w259060 (h : ℕ) (τ : w300491 g) (a : v574918 g) : ℂ := w456816 τ fun i => (a i : ℚ) / (2 * h)
def w777587 : Prop := ∀ g (h : ℕ), 0 < h → ∀ τ ∈ w499241 g, w911996 h (w977481 h) (w259060 h τ) ∧ w070671 h (w259060 h τ)

section
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]
def Top (v : Valuation F Γ) (h : ℤ) (u : v574918 g → F) (a : v574918 g) : Prop := ∀ m : v574918 g, v (u (a + h • m)) ≤ v (u a)
def w767388 (v : Valuation F Γ) (l : ℤ) (u : v574918 g → F) : Prop :=
  ∀ c : v574918 g, v (u (l • c)) ≤ 1 ∧ ∃ m : v574918 g, v (u (l • c + (2 * l) • m)) = 1
def w827422 (v : Valuation F Γ) (σ : F ≃+* F) : Prop :=
  (∀ a, v (σ a) = v a) ∧ ∀ a, v a ≤ 1 → v (σ a - a) < 1
end

end w810138.w527224
