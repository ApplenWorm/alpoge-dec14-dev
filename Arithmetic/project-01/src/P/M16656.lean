import Mathlib
set_option autoImplicit false

namespace w341306.w618655.w828684
open Matrix
theorem w985925 {p : ℕ} (u : Fin p → ℂ) : (vandermonde u).det = ∏ q : Fin p × Fin p, if (q.1 : ℕ) + 1 ≤ q.2 then u q.2 - u q.1 else 1 := by
  rw [det_vandermonde, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter]
  exact Finset.prod_congr (by ext j; simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl) fun _ _ => rfl
theorem v409239 {p : ℕ} (M : Fin p × Fin p → ℂ) : (Matrix.of fun i j => M (i, j)).det =
    (∑ s : Fin p → Fin p, (∏ j, M (j, s j)) * (vandermonde fun j => (((s j : ℕ) : ℤ) : ℂ)).det) / (vandermonde fun j : Fin p => (((j : ℕ) : ℤ) : ℂ)).det := by
  rw [eq_div_iff (det_vandermonde_ne_zero_iff.2 fun i j h => Fin.ext (by exact_mod_cast h)), ← det_mul]
  have e : (Matrix.of fun i j => M (i, j)) * (vandermonde fun j : Fin p => (((j : ℕ) : ℤ) : ℂ)) =
      fun i => ∑ j, M (i, j) • (vandermonde fun j : Fin p => (((j : ℕ) : ℤ) : ℂ)) j := by
    ext i k
    simp [Matrix.mul_apply]
  rw [e]
  refine (detRowAlternating.toMultilinearMap.map_sum _).trans (Finset.sum_congr rfl fun s _ => ?_)
  exact detRowAlternating.toMultilinearMap.map_smul_univ _ _
theorem w136914 (t a : ℂ) : t = a⁻¹ ↔ a * t = 1 ∨ a = 0 ∧ t = 0 := by
  by_cases h : a = 0
  · simp [h]
  · simp only [h, false_and, or_false]
    exact ⟨fun e => e ▸ mul_inv_cancel₀ h, eq_inv_of_mul_eq_one_right⟩
end w341306.w618655.w828684
