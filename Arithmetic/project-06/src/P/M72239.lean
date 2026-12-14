module
public import P.M91011

@[expose] public section

noncomputable section
namespace w439130.w329409.w461013
open w351061

def w146596 (P : Pair) (v : Fin P.n → P.K) : Matrix (Fin P.n) (Fin P.n) P.K :=
  Matrix.of fun l j => P.w107538 j (v l) / v l

def w586702 (P : Pair) (v : Fin P.n → P.K) (i : Fin P.n) : Derivation ℚ P.K P.K :=
  ∑ j, (w146596 P v)⁻¹ j i • P.w107538 j

theorem w491273 (P : Pair) (v : Fin P.n → P.K) (i : Fin P.n) (w : P.K) :
    w586702 P v i w = ∑ j, (w146596 P v)⁻¹ j i * P.w107538 j w := by
  rw [w586702, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp

theorem w914950 (P : Pair) (v : Fin P.n → P.K) (w : Fin P.n → P.K) :
    (Matrix.of fun l i => w586702 P v i (w l) / w l) = w146596 P w * (w146596 P v)⁻¹ := by
  ext l i
  simp only [Matrix.of_apply, Matrix.mul_apply, w491273, w146596, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem w568049 (P : Pair) (v : Fin P.n → P.K) (w573381 : P.w965591 v ≠ 0)
    (w : Fin P.n → P.K) :
    P.w965591 w = (Matrix.of fun l i => w586702 P v i (w l) / w l).det * P.w965591 v := by
  have hu : IsUnit (w146596 P v).det := isUnit_iff_ne_zero.2 w573381
  change (w146596 P w).det = _ * (w146596 P v).det
  rw [w914950, ← Matrix.det_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu,
    Matrix.mul_one]

theorem w687154 (P : Pair) (v : Fin P.n → P.K) (w573381 : P.w965591 v ≠ 0) (i : Fin P.n)
    (w : P.K) :
    P.w965591 (Function.update v i w) = w586702 P v i w / w * P.w965591 v := by
  have hu : IsUnit (w146596 P v).det := isUnit_iff_ne_zero.2 w573381
  set c : Fin P.n → P.K := fun l => w586702 P v l w / w
  have hc : c = Matrix.vecMul (fun j => P.w107538 j w / w) (w146596 P v)⁻¹ := by
    funext l
    simp only [c, Matrix.vecMul, dotProduct, w491273, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have w908846 : (fun j => P.w107538 j w / w) = ∑ l, c l • w146596 P v l := by
    have h : ∑ l, c l • w146596 P v l = Matrix.vecMul c (w146596 P v) := by
      funext j
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    rw [h, hc, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
  have hM : w146596 P (Function.update v i w) =
      (w146596 P v).updateRow i (∑ l, c l • w146596 P v l) := by
    rw [← w908846]
    ext l j
    by_cases hl : l = i
    · subst hl
      simp [w146596]
    · simp [w146596, hl]
  change (w146596 P (Function.update v i w)).det = _
  rw [hM, Matrix.det_updateRow_sum, smul_eq_mul]
  rfl

end w439130.w329409.w461013
