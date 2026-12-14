import P.M42699

open Matrix
open scoped InnerProductSpace

namespace w341306.w776185

theorem w475871 : w211864 → w804453 → w032893 → w590948 := by
  intro w161593 gp w144888 r p T U V N x ε du hN e0 e1 t1
  obtain ⟨-, w586492, -, -, g1, -⟩ := gp _ p fun b => v821038 (x b)
  have a := g1 fun a => v821038 (V * N a * Uᴴ)
  have e : (of fun a b => ⟪v821038 (V * N a * Uᴴ), v821038 (x b)⟫_ℂ) = of fun a b => ⟪v821038 (N a), v821038 (Vᴴ * x b * U)⟫_ℂ := by
    ext a b
    rw [of_apply, of_apply, ((w161593 r).2 _ _).1, ((w161593 r).2 _ _).1, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc U, trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  have b : ∏ a, ‖v821038 (V * N a * Uᴴ)‖ ^ 2 ≤ Real.exp (∑ a, (6 * ε + 2 * ‖v821038 T‖ ^ 4 - ‖v821038 (Tᴴ * N a - N a * Tᴴ)‖ ^ 2)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun a _ => le_trans ?_ (Real.add_one_le_exp _)
    have := w144888 r T (N a) U V ε du (hN a).1 e0 e1 t1
    rw [(hN a).2] at this
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← neg_sub, Real.exp_neg] at b
  rw [← e, ← le_mul_inv_iff₀ (Real.exp_pos _)]
  exact a.trans (mul_le_mul_of_nonneg_left b w586492)

end w341306.w776185
