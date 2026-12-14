module
public import P.M62837
public import P.M18564
import P.M86677
import P.M22454

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field
open w357961 w903466 v767560 w080701
namespace w569962
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ}

theorem w423543 (E : h.w555175 k) (v : Fin k) (a : ℤ) (e : ℕ) {α β : L}
    (w713276 : α * E.g v 0 1 ≠ β * E.g v 0 0) :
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
    exact mul_ne_zero (inv_ne_zero hg) (sub_ne_zero.mpr (Ne.symm w713276))
  show v747052.Sub.v663963 _ (v747052.Sub.map (w904492.w741098 (E.g v) (e + 1)) (w828010 (E.z v) a (e + 1))) =
    v747052.Sub.map (w904492.w741098 (E.g v) e) (w828010 (E.z v) a e)
  rw [w930772 hg, w832254 _ _ _ _ hb]

open Polynomial in
theorem w348686 (E : h.w555175 k) (v : Fin k) (w573381 : E.g v 0 1 ≠ 0) (a : ℤ) (i : ℕ) :
    ∀ m e : ℕ, m + i = e →
      v747052.Sub.v663963 (w904492.w165934 (X ^ i : L[X]) m e) (w211527 E v a e) = w211527 E v a m := by
  induction i with
  | zero =>
    intro m e w049095
    subst w049095
    simp [w904492.w042289.w672041]
  | succ i ih =>
    intro m e w049095
    subst w049095
    have hp : (X : L[X]).natDegree + m ≤ m + 1 := by simp [add_comm]
    rw [pow_succ, ← w904492.w042289.w250377 (X ^ i) hp, ← v747052.Sub.v915491,
      ih (m + 1) (m + (i + 1)) (by omega)]
    have hl : w904492.w165934 (X : L[X]) m (m + 1) = w904492.w271316 (1 : L) 0 m := by
      rw [w904492.w132857]; simp
    rw [hl]
    exact w423543 E v a m (by simpa using w573381)

open Polynomial in
theorem w099942 (E : h.w555175 k) (h₀ : E.w932892 (0, 1)) (s : Fin k → ℕ) (n : ℤ) {e i : ℕ} (hi : i ≤ e) :
    w067366 h i (w868010 E s n e) = w868010 E s n (e - i) := by
  have hc : (toF (w904492.w165934 (X ^ i : (𝓞 L)[X]) (e - i) e) : Matrix (Fin e) (Fin (e - i)) L) =
      w904492.w165934 (X ^ i : L[X]) (e - i) e := by
    change (w904492.w165934 (X ^ i : (𝓞 L)[X]) (e - i) e).map (algebraMap (𝓞 L) L) = _
    rw [w904492.w095231]
    simp
  unfold w067366 w868010
  rw [hc, w322504.v693648]
  refine iInf_congr fun v => ?_
  have w573381 : E.g v 0 1 ≠ 0 := by
    have := h₀.2 v
    simpa [w904492.v999155.v957874] using this
  exact w348686 E v w573381 _ i (e - i) e (Nat.sub_add_cancel hi)

end w569962
end w883580.Field
