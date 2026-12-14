module

public import P.M79521
public import P.M59348
public import P.M48381

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

namespace w978382

variable {A : v746865} {k : ℕ} (node : Fin k → ℤ)

namespace v006515

def v108763 (b : ℕ) (v : Fin k) : Matrix (Fin (2 * b)) (Fin (2 * b)) ℤ :=
  w165934 (Polynomial.taylor (node v) (w391006 node v ^ (2 * b))) (2 * b) (2 * b)

theorem w650179 (b : ℕ) : w229600 node b * w497977 node b = Matrix.blockDiagonal (v108763 node b) := by
  rw [w714590]
  ext ⟨m, v⟩ ⟨m', v'⟩
  simp [Matrix.blockDiagonal_apply, v108763]

theorem w017033 (b : ℕ) (v : Fin k) (i j : Fin (2 * b)) (h : i < j) : v108763 node b v i j = 0 := by
  simp only [v108763, w165934]
  rw [Polynomial.coeff_mul_X_pow', if_neg (not_le.mpr (show (i : ℕ) < j from h))]

theorem w838266 (b : ℕ) (v : Fin k) (i : Fin (2 * b)) :
    v108763 node b v i i = (w391006 node v).eval (node v) ^ (2 * b) := by
  simp only [v108763, w165934]
  rw [Polynomial.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, Polynomial.taylor_coeff_zero,
    Polynomial.eval_pow]

theorem w439738 (hinj : Function.Injective node) (v : Fin k) : (w391006 node v).eval (node v) ≠ 0 := by
  simp only [w391006, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  refine Finset.prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr fun h => ?_
  exact (Finset.mem_erase.mp hw).1 (hinj h).symm

theorem w876028 (hinj : Function.Injective node) (b : ℕ) (v : Fin k) (i : Fin (2 * b)) :
    w837720 ℚ (v108763 node b v) i i ≠ 0 := by
  simp only [w837720, Matrix.map_apply, w838266]
  exact_mod_cast pow_ne_zero _ (w439738 node hinj v)

theorem w317889 (b : ℕ) (v : Fin k) (i j : Fin (2 * b)) (h : i < j) :
    w837720 ℚ (v108763 node b v) i j = 0 := by
  simp [w837720, Matrix.map_apply, w017033 node b v i j h]

theorem w545364 (b : ℕ) :
    w837720 ℚ (w229600 node b) * w837720 ℚ (w497977 node b) = Matrix.blockDiagonal fun v => w837720 ℚ (v108763 node b v) := by
  have h : w837720 ℚ (w229600 node b * w497977 node b) = w837720 ℚ (w229600 node b) * w837720 ℚ (w497977 node b) :=
    Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [← h, w650179]
  exact Matrix.blockDiagonal_map _ _ Int.cast_zero

theorem v026819 (hinj : Function.Injective node) (b : ℕ) :
    IsUnit (w837720 ℚ (w229600 node b) * w837720 ℚ (w497977 node b)).det := by
  rw [w545364, Matrix.det_blockDiagonal, isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  rw [Matrix.det_of_isLowerTriangular _ fun i j h => w317889 node b v i j (OrderDual.toDual_lt_toDual.mp h)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => w876028 node hinj b v i

theorem w187743 (hinj : Function.Injective node) (b : ℕ) {U : Fin k → Fin (2 * b) → A.M.Sub Unit}
    (hU : ∀ v, Monotone (U v)) :
    (w477984 U).v663963 (w837720 ℚ (w229600 node b) * w837720 ℚ (w497977 node b)) = w477984 U := by
  rw [w545364]
  unfold w477984
  rw [v747052.Sub.w953800]
  congr 1
  funext v
  exact w499495 (hU v) (w317889 node b v) (w876028 node hinj b v)

end v006515

theorem w644649 (hinj : Function.Injective node) (b : ℕ) {U : Fin k → Fin (2 * b) → A.M.Sub Unit}
    (hU : ∀ v, Monotone (U v)) :
    ((w477984 U).map (w837720 ℚ (w497977 node b)) : A.M.Sub (Fin (2 * b) × Fin k)) = pull node b (w477984 U) ∧
      ((pull node b (w477984 U)).map (w837720 ℚ (w229600 node b)) : A.M.Sub (Fin (2 * b) × Fin k)) = w477984 U := by
  have hD := v006515.v026819 node hinj b
  rw [Matrix.det_mul] at hD
  have hT : IsUnit (w837720 ℚ (w229600 node b)).det := isUnit_of_mul_isUnit_left hD
  have hP : IsUnit (w837720 ℚ (w497977 node b)).det := isUnit_of_mul_isUnit_right hD
  have hV := v006515.w187743 (A := A) node hinj b hU
  unfold pull
  constructor
  · rw [v747052.Sub.w922803 (Matrix.mul_nonsing_inv _ hP) (Matrix.nonsing_inv_mul _ hP)]
    have w706548 : w837720 ℚ (w229600 node b) =
        (w837720 ℚ (w229600 node b) * w837720 ℚ (w497977 node b)) * (w837720 ℚ (w497977 node b))⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.mul_one]
    rw [w706548, ← v747052.Sub.v915491, hV]
  · rw [v747052.Sub.v116500, v747052.Sub.w922803 (Matrix.mul_nonsing_inv _ hT) (Matrix.nonsing_inv_mul _ hT),
      v747052.Sub.v726718, top_inf_eq]

end w978382

end w920300.w403676
