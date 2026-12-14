module

public import P.M61491
import P.M31838

public section

namespace w387988.w623502

open w351061 w387988.w295499

private lemma w609819 {K : Type} [Field K] {a b c z : K} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (w100591 : z ≠ c) :
    z = c + (c - b) / (v629579 a b c z * ((a - b) / (a - c)) - 1) := by
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have w910096 : a - c ≠ 0 := sub_ne_zero.mpr hac
  have w787745 : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  have w379563 : z - c ≠ 0 := sub_ne_zero.mpr w100591
  have hw : v629579 a b c z * ((a - b) / (a - c)) - 1 = (c - b) / (z - c) := by
    unfold v629579
    field_simp
    ring
  rw [hw, div_div_cancel₀ w787745]
  ring

theorem w474548 : w142955 := by
  intro K _ _ a b c z hab hac hbc w100591
  set w := v629579 a b c z
  set v := w * ((a - b) / (a - c))
  have w573381 := w748277 w ((a - b) / (a - c))
  have hd := w879351 (a - b) (a - c)
  have hv1 : ht (v - 1) ≤ ht v + Real.log 2 := by
    simpa [w658758] using w727055 v 1
  have hq : ht ((c - b) / (v - 1)) ≤ ht (c - b) + ht (v - 1) := w879351 _ _
  have hz : ht z ≤ ht c + ht ((c - b) / (v - 1)) + Real.log 2 := by
    rw [w609819 hab hac hbc w100591]
    exact w080101 _ _
  have hab' := w727055 a b
  have w910096 := w727055 a c
  have w787745 := w727055 c b
  have ha := w552000 a
  have hb := w552000 b
  have hc := w552000 c
  have w463900 := Real.log_two_lt_d9
  linarith

end w387988.w623502
