import P.M75553

namespace w595962

open w242173.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

structure v818345 (ν : Type) [Fintype ν] where
  map : V ν ≃ₗ[ℝ] V ν
  w755921 : (ν → ℤ) × (ν → ℤ)
  w127640 : ∀ l, ∃ l', map (w502884 l) = w502884 l'
  w014816 : ∀ l, ∃ l', map.symm (w502884 l) = w502884 l'
  sym_map : ∀ a b, sym (map a) (map b) = sym a b

def v818345.w643928 (T : v818345 ν) (Ω W : Matrix ν ν ℂ) (κ : ℂ) : Prop :=
  κ ≠ 0 ∧ (∃ A : Matrix ν ν ℂ, A.det ^ 4 = κ ^ 8 ∧ ∀ a, w443008 W (T.map a) = A *ᵥ w443008 Ω a) ∧
    ∀ a, w385834 Ω a = κ * v159054 1 (v422919 2 T.w755921) (w385834 W) (T.map a)

end w595962
