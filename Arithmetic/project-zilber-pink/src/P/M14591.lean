module
public import P.M52273
public import P.M59638
public import P.M90161
public import P.M28661
public import P.M27058
public import P.M69642
import P.M88122

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w456370
open w357961 w357961.w080701 w357961.w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w386240 (p : v921748 L) : 0 ≤ h.w866283 p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)

theorem w106740 (p : v921748 L) (u u' : h.W.M.F) {n : (h.v485645 p).T.tow738040.X} (hn : (h.v485645 p).w907786 n = 0) :
    |(h.v485645 p).b u n - (h.v485645 p).b u' n| ≤ dist u u' * dist n v887503.o := by
  have key := ((h.v485645 p).w453492 u u').2.2.2.2 n v887503.o hn (h.v485645 p).w464316
  simp only [(h.v485645 p).w206923, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (w560912.w473092 (h.v485645 p).w136977 u u') dist_nonneg)

theorem w799140 (ν : h.v001272) (u u' : h.W.M.F) :
    |w228578 ν u - w228578 ν u'| ≤ dist u u' * h.w606687 ν := by
  unfold w228578 v166225.w606687
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have hw := w386240 h p
  calc |h.w866283 p * (h.v485645 p).b u (ν.n p) - h.w866283 p * (h.v485645 p).b u' (ν.n p)|
      = h.w866283 p * |(h.v485645 p).b u (ν.n p) - (h.v485645 p).b u' (ν.n p)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    _ ≤ h.w866283 p * (dist u u' * dist (ν.n p) v887503.o) :=
        mul_le_mul_of_nonneg_left (w106740 h p u u' (ν.w907786 p)) hw
    _ = dist u u' * (h.w866283 p * dist (ν.n p) v887503.o) := by ring

theorem w874321 (ν : h.v001272) : 0 ≤ h.w606687 ν :=
  Finset.sum_nonneg fun p _ => mul_nonneg (w386240 h p) dist_nonneg

theorem w802487 {Γ Δ : Type} {W₀ : w131897 → Γ} {Z : w131897 → Δ} (hW : Loc W₀) (w512847 : Loc Z)
    (w067157 : Indep W₀ Z) {S t : h.W.M.F} (hS : w521195 S) (w329909 : v050344 Z S) (ht : w521195 t) (w475758 : v050344 W₀ t)
    (htP : w950391 h t) (p : v921748 L) : 0 ≤ (h.v485645 p).b S ((h.v485645 p).v885041 t) := by
  haveI := h.w175832
  have h0 : w530770 t S = 0 := w080701.w145035 w067157 ht w475758 w329909
  have hc : w530770 S.w219048 t.w219048 = 0 := by
    rw [w560912.w401340 (h.v485645 p).w136977, w080701.w521195.v463997 hS, w044525, h0]; ring
  exact hc ▸ ((h.v485645 p).w429547 S t).1

end w883580.Field.v690086.w456370
