module
public import P.M41487

@[expose] public section

noncomputable section

namespace w387988.w206840

open Polynomial w351061

private theorem w098746 {F : Type} [Field F] [NumberField F] (b : ℝ) (x : F) :
    ∀ (m : ℕ) (P : F[X]), P.natDegree ≤ m → (∀ k, ht (P.coeff k) ≤ b) →
      ht (P.eval x) ≤ m * (ht x + Real.log 2) + (m + 1) * b := by
  intro m
  induction m with
  | zero =>
    intro P hP hb
    rw [eq_C_of_natDegree_le_zero hP, eval_C]
    simpa using hb 0
  | succ m ih =>
    intro P hP hb
    have hQ : P.divX.natDegree ≤ m := by
      rw [natDegree_divX_eq_natDegree_tsub_one]
      omega
    have h₁ := ih P.divX hQ fun k => by simpa [coeff_divX] using hb (k + 1)
    have h₂ := w080101 (P.divX.eval x * x) (P.coeff 0)
    have h₃ := w748277 (P.divX.eval x) x
    rw [← divX_mul_X_add P]
    simp only [eval_add, eval_mul, eval_X, eval_C]
    push_cast
    linarith [hb 0]

theorem w630024 : w124789 := by
  intro F _ _ P n b x hP hb
  have hx := w552000 x
  have hb₀ : 0 ≤ b := (w552000 _).trans (hb 0)
  have w463900 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h := w098746 b x n P hP hb
  nlinarith

end w387988.w206840
