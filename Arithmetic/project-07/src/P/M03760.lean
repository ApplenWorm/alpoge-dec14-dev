module
public import P.M20457

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module w351061

section Helpers
variable {F : Type} [Field F] [NumberField F]

private theorem w042385 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos

private theorem w034531 : ht (1 : F) = 0 := by rw [ht, logHeight₁_one, zero_div]

private theorem w520024 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := w042385 (F := F)
  have h := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at h
  simp only [ht]
  rw [div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne']
  linarith [mul_comm (Real.log 2) (finrank ℚ F : ℝ)]

private theorem w060849 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  simp only [ht]
  rw [← add_div]
  exact div_le_div_of_nonneg_right (logHeight₁_mul_le x y) w042385.le

private theorem w760132 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  refine (w060849 x y⁻¹).trans ?_
  simp only [ht, logHeight₁_inv, le_refl]

private theorem w422196 (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, ht, logHeight₁_zero, zero_div, le_refl]
  | succ n ih =>
    have h := w520024 (n : F) 1
    rw [w034531] at h
    push_cast
    linarith

private theorem w604504 (x : F) (n : ℕ) :
    ht (x ^ n) ≤ n * ht x := by
  induction n with
  | zero => simp only [pow_zero, w034531, Nat.cast_zero, zero_mul, le_refl]
  | succ n ih =>
    rw [pow_succ]
    have h := w060849 (x ^ n) x
    push_cast
    linarith

end Helpers

theorem w534072 {F : Type} [Field F] [NumberField F] (a b c x y : F) :
    ∑ j, ht (w407154 a b c j) + ∑ l, ht (w772291 a x y l) ≤
      5 * ht a + 3 * ht b + ht c + 4 * ht x + 2 * ht y + 50 := by
  simp only [Fin.sum_univ_five, Fintype.sum_sum_type, Fin.sum_univ_four, Finset.univ_unique,
    Finset.sum_singleton, w407154, w772291, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
  have w911673 : ht (6 : F) ≤ 6 * Real.log 2 := by exact_mod_cast w422196 (F := F) 6
  have h4 : ht (4 : F) ≤ 4 * Real.log 2 := by exact_mod_cast w422196 (F := F) 4
  have w353514 : ht (27 : F) ≤ 27 * Real.log 2 := by exact_mod_cast w422196 (F := F) 27
  have h3 : ht (3 : F) ≤ 3 * Real.log 2 := by exact_mod_cast w422196 (F := F) 3
  have h2 : ht (2 : F) ≤ 2 * Real.log 2 := by exact_mod_cast w422196 (F := F) 2
  have w773225 := w604504 a 3
  have hb2 := w604504 b 2
  have hx2 := w604504 x 2
  have e1 := w520024 (4 * a ^ 3) (27 * b ^ 2)
  have e2 := w060849 (4 : F) (a ^ 3)
  have w694113 := w060849 (27 : F) (b ^ 2)
  have f1 := w760132 (3 * x ^ 2 + a) 2
  have f2 := w520024 (3 * x ^ 2) a
  have w207706 := w060849 (3 : F) (x ^ 2)
  have g1 := w520024 x 1
  have g2 := w520024 y 1
  rw [w034531] at g1 g2
  have hl := Real.log_two_lt_d9
  push_cast at w773225 hb2 hx2
  linarith

end w387988.Integral
