import Mathlib

namespace w826873

open RealInnerProductSpace

structure v415492 (R V : Type) [Ring R] [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  embed : R →+ V
  action : R →+ V →ₗ[ℝ] V
  adjoint : R → R
  w600998 : ∀ a b, embed (a * b) = action a (embed b)
  w873740 : ∀ a u v, ⟪action a u, v⟫ = ⟪u, action (adjoint a) v⟫
  w830272 : ∀ a b x, ⟪embed (a * x), embed b⟫ = ⟪embed a, embed (b * adjoint x)⟫
  w084997 : ∀ a v, ‖action a v‖ ≤ ‖embed a‖ * ‖v‖
  integral : ∀ a b, ∃ z : ℤ, ⟪embed a, embed b⟫ = z
  injective : Function.Injective embed

def v604456 {M V : Type} [AddCommGroup M] [NormedAddCommGroup V] (ι : M →+ V) : Prop := ∀ m ≠ 0, 1 ≤ ‖ι m‖

structure w654520 {M V κ : Type} [AddCommGroup M] [NormedAddCommGroup V] [NormedSpace ℝ V] (ι : M →+ V) (x : κ → M)
    (ρ : ℕ) : Prop where
  independent : LinearIndependent ℝ fun k => ι (x k)
  w223354 : ∀ m, ι m ∈ Submodule.span ℝ (Set.range fun k => ι (x k))
  short : ∀ k, ‖ι (x k)‖ ≤ ρ

end w826873
