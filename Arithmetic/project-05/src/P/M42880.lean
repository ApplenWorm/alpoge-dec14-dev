module
public import P.M43313

@[expose] public section

noncomputable section

namespace w439130.w408040.w064542

open MvPolynomial

variable {K : Type} [Field K] {n : ℕ}

theorem w468555 (G H : Matrix (Fin n) (Fin n) K) (q : MvPolynomial (Fin n) K) :
    subst (G * H) q = subst H (subst G q) := by
  unfold subst
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun i => ?_
  simp only [aeval_X, AlgHom.comp_apply, map_sum, map_mul, aeval_C, algebraMap_eq, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc]

theorem w234119 (q : MvPolynomial (Fin n) K) : subst 1 q = q := by
  unfold subst
  have h : (fun i => ∑ j, C ((1 : Matrix (Fin n) (Fin n) K) i j) * X j) = X := by
    funext i
    simp [Matrix.one_apply]
  rw [h, aeval_X_left_apply]

abbrev w385439 (G : Matrix (Fin n) (Fin n) K) (N : ℕ) : K := LinearMap.det (w185053 G N)

private theorem w337315 (G H : Matrix (Fin n) (Fin n) K) (N : ℕ) :
    w385439 (G * H) N = w385439 G N * w385439 H N := by
  have h : w185053 (G * H) N = (w185053 H N).comp (w185053 G N) := by
    ext q
    simp [w185053, w468555]
  rw [w385439, h, LinearMap.det_comp, mul_comm]

theorem w318765 (N : ℕ) : w385439 (1 : Matrix (Fin n) (Fin n) K) N = 1 := by
  have h : w185053 (1 : Matrix (Fin n) (Fin n) K) N = LinearMap.id := by
    ext q
    simp [w185053, w234119]
  rw [w385439, h, LinearMap.det_id]

theorem w869929 [CharZero K] {i j : Fin n} (hij : i ≠ j) (c : K) :
    Matrix.diagonal (Function.update 1 i 2) * Matrix.transvection i j c *
        Matrix.diagonal (Function.update 1 i 2⁻¹) = Matrix.transvection i j (c + c) := by
  ext a b
  simp only [Matrix.transvection, Matrix.mul_add, Matrix.mul_one, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.add_apply, Matrix.single_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases ha : a = i <;> by_cases hb : b = i <;> subst_vars <;> simp_all [hij.symm] <;>
    split_ifs <;> simp_all [two_mul]

theorem w502527 : w836439 := by
  intro K _ _ n N i j c hij
  set x := w385439 (Matrix.transvection i j c) N with hx
  have hsq : x * x = x := by
    have h1 : w385439 (Matrix.transvection i j (c + c)) N = x * x := by
      rw [← Matrix.transvection_mul_transvection_same (h := hij), w337315]
    have h2 : w385439 (Matrix.transvection i j (c + c)) N = x := by
      rw [← w869929 hij, w337315, w337315, mul_right_comm,
        ← w337315, Matrix.diagonal_mul_diagonal]
      have hd : (fun a => Function.update (1 : Fin n → K) i 2 a * Function.update (1 : Fin n → K) i 2⁻¹ a) = 1 := by
        funext a
        by_cases ha : a = i
        · subst ha
          simp
        · simp [Function.update_of_ne ha]
      rw [hd, show Matrix.diagonal (1 : Fin n → K) = 1 from Matrix.diagonal_one, w318765, one_mul]
    rw [← h1, h2]
  have w713276 : x ≠ 0 := by
    intro h0
    have h := w337315 (Matrix.transvection i j c) (Matrix.transvection i j (-c)) N
    rw [Matrix.transvection_mul_transvection_same (h := hij), add_neg_cancel, Matrix.transvection_zero, w318765,
      ← hx, h0, zero_mul] at h
    exact one_ne_zero h
  exact mul_left_cancel₀ w713276 (by rw [hsq, mul_one])

end w439130.w408040.w064542
