import Mathlib
set_option autoImplicit false

open MvPolynomial
namespace w341306.w776185.v999912
variable {n : ℕ} {R : Type} [Ring R] (θ : MvPolynomial (Fin n) ℂ →+* R) {F ξ : MvPolynomial (Fin n) ℂ} (k : ∀ i, θ (pderiv i F) = 0)
include k

theorem v509967 {d : ℕ} (d1 : 1 ≤ d) (s : ∀ i, ∃ N : ℕ, (X i : MvPolynomial (Fin n) ℂ) ^ N ∈ Ideal.span (Set.range fun j => pderiv j F)) (hξ : ξ.IsHomogeneous d) : IsNilpotent (θ ξ) := by
  have x : ∀ i, X i ∈ (RingHom.ker θ).radical := fun i => (s i).imp fun N hN => Ideal.span_le.2 (Set.range_subset_iff.2 k) hN
  have e : ξ = C (d : ℂ)⁻¹ * ∑ i, X i * pderiv i ξ := by
    rw [hξ.sum_X_mul_pderiv, nsmul_eq_mul, ← map_natCast (C : ℂ →+* MvPolynomial (Fin n) ℂ), ← mul_assoc, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega)), map_one, one_mul]
  obtain ⟨N, hN⟩ := Ideal.mul_mem_left _ (C (d : ℂ)⁻¹) (Ideal.sum_mem _ fun i (_ : i ∈ Finset.univ) => Ideal.mul_mem_right (pderiv i ξ) _ (x i))
  rw [← e, RingHom.mem_ker, map_pow] at hN
  exact ⟨N, hN⟩

theorem v833398 (h : ξ ∈ Submodule.span ℂ (Set.range fun q : Fin n × Fin n => X q.1 * pderiv q.2 F)) : θ ξ = 0 := by
  induction h using Submodule.span_induction with
  | mem a h => obtain ⟨q, rfl⟩ := h; rw [map_mul, k, mul_zero]
  | zero => exact map_zero θ
  | add a b _ _ h h' => rw [map_add, h, h', add_zero]
  | smul c a _ h => rw [smul_eq_C_mul, map_mul, h, mul_zero]
end w341306.w776185.v999912
