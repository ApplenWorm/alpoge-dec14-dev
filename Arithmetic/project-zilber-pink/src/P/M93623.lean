module
public import P.M89322
public import P.M38796
public import P.M71284
public import P.M09715

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

theorem w648824.w318375 (j : ℕ) {de e : ℝ} (hde : 0 < de) (he : 0 ≤ e) (w040587 w844682 w410407 w013148 w951282 lL : ℝ) (i : ℕ) (μ : ℝ) :
    w648824.w104644 j de e w040587 w844682 w410407 w013148 w951282 lL i μ =
      max (min (4 * max (w825613.v872073 (w648824.w464261 w040587 w844682 μ) e ((4 * j + 2) ^ 3) i - w825613.v872073 1 0 ((4 * j + 2) ^ 3) j) 0) 1 +
          min (20 / de * w825613.v872073 (w648824.w464261 w410407 w013148 μ) e ((4 * j + 2) ^ 3) i) 1 +
          min (20 / de * w825613.v872073 (w648824.w464261 w951282 lL μ) e ((4 * j + 2) ^ 3) i) 1 - 2) 0 := by
  unfold w648824.w104644
  set x := w825613.v872073 (w648824.w464261 w040587 w844682 μ) e ((4 * j + 2) ^ 3) i - w825613.v872073 1 0 ((4 * j + 2) ^ 3) j with w099048
  set B := min (20 / de * w825613.v872073 (w648824.w464261 w410407 w013148 μ) e ((4 * j + 2) ^ 3) i) 1 with w332491
  set C := min (20 / de * w825613.v872073 (w648824.w464261 w951282 lL μ) e ((4 * j + 2) ^ 3) i) 1 with w517777
  have hB : B ≤ 1 := min_le_right _ _
  have hC : C ≤ 1 := min_le_right _ _
  rcases le_or_gt 0 x with hx | hx
  · rw [max_eq_left hx]
  · have h1 : min (4 * x) 1 ≤ 4 * x := min_le_left _ _
    have h2 : min (4 * max x 0) 1 ≤ 0 := by
      rw [max_eq_right hx.le]
      simp
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]

end w883580
