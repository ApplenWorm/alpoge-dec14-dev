module

public import P.M87319
public import P.M18564

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w080701

theorem w230930 {A : v746865} {k : ℕ} (E : v746865.w494126 A k) (v : Fin k) (a : ℤ) (e : ℕ) :
    v747052.Sub.v663963 (w904492.w271316 (E.g v 0 0) (E.g v 0 1) e) (w211527 E v (a + 1) (e + 1)) = w211527 E v a e := by
  have hg := E.det v
  have hu : E.g v * (E.g v)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg)
  have w783849 : E.g v 0 0 * (E.g v)⁻¹ 0 0 + E.g v 0 1 * (E.g v)⁻¹ 1 0 = 1 := by
    have := congrFun (congrFun hu 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have w254759 : E.g v 0 0 * (E.g v)⁻¹ 0 1 + E.g v 0 1 * (E.g v)⁻¹ 1 1 = 0 := by
    have := congrFun (congrFun hu 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  show v747052.Sub.v663963 _ (v747052.Sub.map (w904492.w741098 (E.g v) (e + 1)) (w828010 (E.z v) (a + 1) (e + 1))) =
    v747052.Sub.map (w904492.w741098 (E.g v) e) (w828010 (E.z v) a e)
  rw [w930772 hg, w783849, w254759, w099113]

theorem w458389 {A : v746865} {k : ℕ} (E : v746865.w494126 A k) (v : Fin k) (a : ℤ) (e : ℕ) {α β : ℚ}
    (h : α * E.g v 0 1 ≠ β * E.g v 0 0) :
    v747052.Sub.v663963 (w904492.w271316 α β e) (w211527 E v a (e + 1)) = w211527 E v a e := by
  have hg := E.det v
  have hb : α * (E.g v)⁻¹ 0 1 + β * (E.g v)⁻¹ 1 1 ≠ 0 := by
    have e1 : (E.g v)⁻¹ 0 1 = (E.g v).det⁻¹ * -E.g v 0 1 := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      simp
    have e2 : (E.g v)⁻¹ 1 1 = (E.g v).det⁻¹ * E.g v 0 0 := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      simp
    rw [e1, e2]
    have w694113 : α * ((E.g v).det⁻¹ * -E.g v 0 1) + β * ((E.g v).det⁻¹ * E.g v 0 0) =
        (E.g v).det⁻¹ * (β * E.g v 0 0 - α * E.g v 0 1) := by ring
    rw [w694113]
    exact mul_ne_zero (inv_ne_zero hg) (sub_ne_zero.mpr (Ne.symm h))
  show v747052.Sub.v663963 _ (v747052.Sub.map (w904492.w741098 (E.g v) (e + 1)) (w828010 (E.z v) a (e + 1))) =
    v747052.Sub.map (w904492.w741098 (E.g v) e) (w828010 (E.z v) a e)
  rw [w930772 hg, w832254 _ _ _ _ hb]

theorem w284241 {A : v746865} {k : ℕ} (E : v746865.w494126 A k) (v : Fin k) (a : ℤ) (e : ℕ) (α β : ℚ) :
    v747052.Sub.map (w904492.w271316 α β e) (w211527 E v a e) ≤ w211527 E v a (e + 1) := by
  have hg := E.det v
  rw [v747052.Sub.w122697]
  show v747052.Sub.map (w904492.w741098 (E.g v) e) (w828010 (E.z v) a e) ≤
    v747052.Sub.v663963 _ (v747052.Sub.map (w904492.w741098 (E.g v) (e + 1)) (w828010 (E.z v) a (e + 1)))
  rw [w930772 hg]
  exact v747052.Sub.v146988 _ (w938138 _ _ _ _ _)

end w883580
