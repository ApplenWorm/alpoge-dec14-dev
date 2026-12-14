import P.M09421

namespace w595962

open w242173.K Matrix

variable {h : ℕ} (W : Matrix (Fin h) (Fin h) ℂ)

noncomputable def w512159 (κ : ℂ) (k : ℕ) (z : V (Fin h)) (l : (Fin h → ℤ) × (Fin h → ℤ)) : ℂ :=
  κ * v159054 1 (v422919 k l) (w385834 W) z

structure w426358 (v : V (Fin h) →ₗ[ℝ] V (Fin h)) : Prop where
  complex : ∃ M : Matrix _ _ ℂ, ∀ a, w443008 W (v a) = M *ᵥ w443008 W a
  integral : ∀ l, ∃ m, v (w502884 l) = w502884 m

structure w094033 (R : Subring ℂ) (r t : ℕ) (B : V (Fin h) → V (Fin h) → ℝ) (F : V (Fin h) → ℂ) : Prop where
  w499379 : ∃ (v : V (Fin h) → Fin h → ℂ) (f : (Fin h → ℂ) → ℂ), Differentiable ℂ f ∧
    (∀ a, F a = ex (v a ⬝ᵥ w443008 W a) * f (w443008 W a)) ∧ ∀ a b, v a ⬝ᵥ w443008 W b = v b ⬝ᵥ w443008 W a + B a b
  period : ∀ l x, ex (B (r ^ 2 • w502884 l) x) * F (x + r ^ 2 • w502884 l) = ((-1) ^ (l.1 ⬝ᵥ l.2)) ^ t * F x
  value : ∀ (i : ℕ) l, F (v422919 (r ^ i) l) ∈ R

end w595962
