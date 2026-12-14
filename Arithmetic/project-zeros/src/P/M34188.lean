module
public import P.M02025
public import P.M51104
public import P.M63356
public import P.M50574
public import P.M13756
public import P.M51185
public import P.M68977
public import P.M10674

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755.v249888
open w357961 w357961.w075803 w903466 w920300.w296662
namespace w413537
variable {p : ℕ} [Fact p.Prime]

theorem w008069 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {M : Matrix ρ ρ (v608917 p)}
    (hM : IsUnit M.det) : w012146 M := by
  have w557112 : IsUnit ((WittVector.constantCoeff : v608917 p →+* w080701.w702044 p).mapMatrix M).det := by
    rw [← RingHom.map_det]; exact hM.map _
  have key := Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 w557112)
  unfold w012146
  convert key using 1
  funext α l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem w034562 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {d : ρ → v608917 p} (hd : ∀ r, IsUnit (d r)) :
    w012146 (Matrix.diagonal d) :=
  w008069 (by rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.mpr hd)

theorem w117545 {v : v608917 p} (w573381 : (p : v608917 p) ∣ v - 1) : IsUnit v := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  obtain ⟨y, hy⟩ := w573381
  have h0 : WittVector.constantCoeff (v - 1) = 0 := by
    rw [hy, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  rw [map_sub, map_one, sub_eq_zero, WittVector.constantCoeff_apply] at h0
  rw [h0]; exact one_ne_zero

theorem w543526 {n : ℕ} (f : Fin n → ℝ≥0) (m c : ℕ) : w499190 f (m + c) ≤ w499190 f m := by
  unfold w499190
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : m + c ≤ (j : ℕ)
  · simp [h, show m ≤ (j : ℕ) by omega]
  · simp [h]

theorem w934001 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y) (s : v608917 p) :
    Matrix.transvection x y s =
      (1 : Matrix ρ ρ (v608917 p)).updateRow x (Pi.single x 1 + s • (Pi.single y 1 : ρ → v608917 p)) := by
  refine Matrix.ext fun r l => ?_
  by_cases hr : r = x
  · subst hr
    by_cases hl : l = r
    · subst hl; simp [Matrix.transvection, hxy.symm]
    · by_cases w331628 : l = y
      · subst w331628; simp [Matrix.transvection, hxy]
      · simp [Matrix.transvection, hl, w331628, Ne.symm hl, Ne.symm w331628]
  · simp [Matrix.transvection, hr, Ne.symm hr]

def w581503 {ρ : Type} [DecidableEq ρ] (x y : ρ) (v : (v608917 p)ˣ) : ρ → v608917 p :=
  fun r => if r = x then (v : v608917 p) else if r = y then ((v⁻¹ : (v608917 p)ˣ) : v608917 p) else 1

theorem w952833 {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y) (v : (v608917 p)ˣ) :
    Matrix.diagonal (w581503 x y v) = Matrix.transvection x y (v : v608917 p) *
      (Matrix.transvection y x (-((v⁻¹ : (v608917 p)ˣ) : v608917 p)) * (Matrix.transvection x y (v : v608917 p) *
        (Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * Matrix.transvection x y (-1))))) := by
  rw [show Matrix.transvection x y (-1 : v608917 p) * (Matrix.transvection y x 1 * Matrix.transvection x y (-1)) =
      Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * (Matrix.transvection x y (-1) * 1)) by rw [mul_one]]
  have w573381 : (v : v608917 p) * ((v⁻¹ : (v608917 p)ˣ) : v608917 p) = 1 := Units.mul_inv v
  refine Matrix.ext fun r l => ?_
  by_cases hrx : r = x
  · rw [hrx]
    simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
      Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, w581503, Matrix.diagonal_apply]
    by_cases w246520 : l = x
    · rw [w246520]; simp [hxy.symm]
    · by_cases w331628 : l = y
      · rw [w331628]; simp [hxy, w573381]
      · simp [Ne.symm w246520, Ne.symm w331628]
  · by_cases w932241 : r = y
    · rw [w932241]
      simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
        Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, w581503, Matrix.diagonal_apply]
      by_cases w246520 : l = x
      · rw [w246520]; simp [hxy.symm]
      · by_cases w331628 : l = y
        · rw [w331628]; simp [hxy, hxy.symm]
        · simp [Ne.symm w246520, Ne.symm w331628]
    · simp only [Matrix.transvection_mul_apply_of_ne _ _ _ _ hrx, Matrix.transvection_mul_apply_of_ne _ _ _ _ w932241,
        w581503, Matrix.diagonal_apply, Matrix.one_apply, hrx, w932241, ite_false]

end w413537
end w920300.w296662.w565755.v249888
