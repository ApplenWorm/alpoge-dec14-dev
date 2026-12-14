module
public import P.M42796
public import P.M59638
public import P.M17602

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w334622
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L) (p : v921748 L)

theorem w965826 {u u' y : h.W.M.F} (hu : w950391 h u) (hu' : w950391 h u')
    (w339905 : w560912.w880964 u u') (h0 : u ⊞₂ u' = 0) (hk : w560912.w746031 u u' y)
    (hr : w560912.w880964 (h.w420401 p u) (h.w420401 p u')) :
    w560912.w746031 (h.w420401 p u) (h.w420401 p u') (h.w420401 p y) ∧ w530770 (h.w420401 p y) (h.w420401 p u) = w530770 y u ∧
      h.w420401 p (y ⊞₂ u) = h.w420401 p y ⊞₂ h.w420401 p u := by
  have key : ∀ a b : h.W.M.F, w530770 a b ≤ w530770 (h.w420401 p a) (h.w420401 p b) :=
    fun a b => (w560912.w023146 _ (fun S => (h.res p).w884336 S) (h.res p).w771813 a b).1
  have w532320 := (w339905.w584887 y).1 hk
  have hle := hr.w572674 (h.w420401 p y)
  have h1 := key y u
  have h2 := key y u'
  have hip : w530770 (h.w420401 p y) (h.w420401 p u) = w530770 y u := by linarith
  refine ⟨(hr.w584887 _).2 (by linarith), hip, ?_⟩
  exact w560912.w749858 _ (fun S => (h.res p).w884336 S) (h.res p).w771813 y u hip

end w883580.Field.v690086.w993584.w334622
