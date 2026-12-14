module
public import P.M55102
public import P.M65625

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm
open w901998 EisensteinSeries ModularForm

theorem w908605 : w136691 := by
  refine ⟨![fun q => w587170 3 240 q ^ 3, fun q => w587170 5 (-504) q ^ 2],
    ![fun n => PowerSeries.coeff n (w551513 3 240 ^ 3),
      fun n => PowerSeries.coeff n (w551513 5 (-504) ^ 2)], ?_, ?_, ?_, ?_⟩
  · intro i q hq
    fin_cases i
    · exact w137517 (k := 3) (by norm_num) 240 3 hq
    · exact w137517 (k := 5) (by norm_num) (-504) 2 hq
  · intro i γ τ
    fin_cases i
    · change w587170 3 240 _ ^ 3 = _ * w587170 3 240 _ ^ 3
      rw [w071259, w071259, w756897 E₄ γ τ]
      ring
    · change w587170 5 (-504) _ ^ 2 = _ * w587170 5 (-504) _ ^ 2
      rw [w251916, w251916, w756897 E₆ γ τ]
      ring
  · intro i Y hY w722820 q hq
    fin_cases i
    · refine (w261177 (k := 3) (by norm_num) 240 (m := 3) (by norm_num) hY w722820
        hq).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      unfold w033857
      push_cast
      norm_num [Nat.factorial]
    · refine (w261177 (k := 5) (by norm_num) (-504) (m := 2) (by norm_num) hY w722820
        hq).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      unfold w033857
      push_cast
      norm_num [Nat.factorial]
  · intro D c hc
    refine w012322 (u0 := fun q => w587170 3 240 q ^ 3)
      (u1 := fun q => w587170 5 (-504) q ^ 2) ?_ (fun r => ?_) D c hc
    · refine w846219
        (a := fun n => ((PowerSeries.coeff n (w551513 5 (-504) ^ 2) : ℤ) : ℂ))
        (fun h => ?_) fun q hq => w137517 (k := 5) (by norm_num) (-504) 2 hq
      have h0 := congrFun h 0
      simp [w965180] at h0
    · refine w846219
        (a := fun n => ((PowerSeries.coeff n (w551513 3 240 ^ 3) : ℤ) : ℂ) -
          r * ((PowerSeries.coeff n (w551513 5 (-504) ^ 2) : ℤ) : ℂ))
        (fun h => ?_) fun q hq => ?_
      · have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp only [w965180, w360665, Pi.zero_apply] at h0 h1
        push_cast at h0 h1
        have hr : r = 1 := by linear_combination -h0
        rw [hr] at h1
        norm_num at h1
      · convert (w137517 (k := 3) (by norm_num) 240 3 hq).sub
          ((w137517 (k := 5) (by norm_num) (-504) 2 hq).mul_left r) using 1
        ext n
        ring

end w387988
