module
public import P.M62837
public import P.M18564

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field.w569962.w842134
open w357961 w903466 w080701

theorem w230930 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ} (E : h.w555175 k) (v : Fin k) (a : ℤ) (e : ℕ) :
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

theorem w284241 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ} (E : h.w555175 k) (v : Fin k) (a : ℤ) (e : ℕ) (α β : L) :
    v747052.Sub.map (w904492.w271316 α β e) (w211527 E v a e) ≤ w211527 E v a (e + 1) := by
  have hg := E.det v
  rw [v747052.Sub.w122697]
  show v747052.Sub.map (w904492.w741098 (E.g v) e) (w828010 (E.z v) a e) ≤
    v747052.Sub.v663963 _ (v747052.Sub.map (w904492.w741098 (E.g v) (e + 1)) (w828010 (E.z v) a (e + 1)))
  rw [w930772 hg]
  exact v747052.Sub.v146988 _ (w938138 _ _ _ _ _)

end w883580.Field.w569962.w842134
