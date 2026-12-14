module
public import P.M25131
public import P.M73159

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w883580.Field
open w357961 w357961.w080701 w903466

namespace v166225
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem small (p : v921748 L) (y : h.W.M.F) (n : (h.A.res p.1.P).M.F) (hn : w521195 n) :
    w225675 (w962033 y) ≤ dist (h.w420401 p y) n := by
  have hK := w070370 (X := h.W.M.F)
  have hK' := w070370 (X := (h.A.res p.1.P).M.F)
  have hpc := w304560 hK.1 hK.2 y
  have hθ : w610132 (w962033 y) := hpc.1
  have hinv : w610132 (h.w420401 p (w962033 y)) := fun g => by
    rw [w058570.v050755, ← h.w925127, ← w058570.v050755, hθ g]
  have hny := (h.w194888 p y).2
  have w411047 := (h.w194888 p (w962033 y)).2
  have hd := h.w586893 p y (w962033 y)
  have h2 : w530770 y (w962033 y) ≤ w530770 (h.w420401 p y) (h.w420401 p (w962033 y)) := by
    unfold w530770
    rw [hny, w411047]
    have := pow_le_pow_left₀ dist_nonneg hd 2
    linarith
  have h1 : w530770 y (w962033 y) = w225675 (w962033 y) ^ 2 := hpc.2.1
  have w194003 := w304560 hK'.1 hK'.2 (h.w420401 p y)
  have h3 : w530770 (h.w420401 p y) (h.w420401 p (w962033 y)) ≤ w530770 (w962033 (h.w420401 p y)) (h.w420401 p (w962033 y)) :=
    w194003.2.2.1 _ hinv
  have h4 : ∀ a b : (h.A.res p.1.P).M.F, w530770 a b ≤ w225675 a * w225675 b := fun a b => by
    have hab : |w225675 a - w225675 b| ≤ dist a b := abs_dist_sub_le a b 0
    have hsq : (w225675 a - w225675 b) ^ 2 ≤ dist a b ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    unfold w530770
    nlinarith
  have h5 : w225675 (w962033 (h.w420401 p y)) ≤ dist (h.w420401 p y) n := by
    have w143865 : w962033 n = 0 := (w999140 n).1 hn
    have hl := (v767560.w576907 (hK'.1.w014900 hK'.2)).dist_le_mul (h.w420401 p y) n
    simp only [NNReal.coe_one, one_mul] at hl
    calc w225675 (w962033 (h.w420401 p y)) = dist (w962033 (h.w420401 p y)) (w962033 n) := by rw [w143865]; rfl
      _ ≤ dist (h.w420401 p y) n := hl
  have ha : 0 ≤ w225675 (w962033 y) := dist_nonneg
  have hb : 0 ≤ w225675 (w962033 (h.w420401 p y)) := dist_nonneg
  have w137697 : w225675 (w962033 y) ^ 2 ≤ w225675 (w962033 (h.w420401 p y)) * w225675 (w962033 y) := by
    have := h4 (w962033 (h.w420401 p y)) (h.w420401 p (w962033 y))
    rw [w411047] at this
    linarith
  have hle : w225675 (w962033 y) ≤ w225675 (w962033 (h.w420401 p y)) := by
    by_contra hc
    push_neg at hc
    nlinarith
  exact hle.trans h5

end v166225

end w883580.Field
