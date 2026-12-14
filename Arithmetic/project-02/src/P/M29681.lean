import P.M26994
import P.M85140
import P.M40265

namespace w439130.w902588.w880667

open Module v581810
open scoped Classical NNReal

theorem w115903 : w461619 := by
  intro w265480 K L Ω F _ _ _ _ _ _ t ht X b S M hP β n q
  have cl := w265480.w482450
  obtain ⟨f2, v1, v2, w802905⟩ := K.w083519 L Ω F t ht X b S M hP β
  have go := fun h => (K.w140320 L Ω F t ht X b S M hP β h).2
  generalize M.gen X β = g at *
  have w586492 : g ≠ 0 := fun h => by simp [h, w289150.w393737] at v1
  have e : ∀ i, q * g ^ n = q / X.D (M.z i) ^ n * (g / X.D (M.z i) ^ (-1 : ℤ)) ^ n := fun i => by
    have := zpow_ne_zero n (K.vertex L Ω F t ht X b S M hP i).2.2
    rw [zpow_neg_one, div_inv_eq_mul, mul_zpow]
    field_simp
  have w340883 : ∀ i, M.w393737 X (-1) i g = 1 → M.v i (q * g ^ n) = M.w393737 X n i q := fun i h => by
    rw [e i, map_mul, map_zpow₀, show M.v i _ = 1 from h, one_zpow, mul_one, w289150.w393737]
  have s0 := ((K.skel L S).2.2.1 β).1
  have u0 := div_ne_zero (show M.w785338 X (-1) g β.1 ≠ 0 from (hP.tow398337.w978195 v1.le).1 v1) s0
  refine ⟨w340883 _ v1, w340883 _ v2, fun q0 x hx => ?_, _, zpow_ne_zero n u0, ?_, fun h => ?_, fun h => ?_⟩
  · rw [cl.w633397 _ _ _ _ _ q0 (zpow_ne_zero _ w586492), x.w674486 cl.w633397 w586492, f2 x hx]
  · rw [β.2.w674486 cl.w633397 u0, w802905, mul_zero]
  · rw [β.2.v722519 cl u0 w802905, β.2.v994837 cl.w633397 cl.w252861 cl.w041664 cl.w701526 (c := 1) (by simpa using go h),
      one_zpow]
  · rw [e β.1, hP.w574632 _ _ _ h (by rw [map_zpow₀, show M.v _ _ = 1 from v1, one_zpow]), hP.tow398337.w096968 v1,
      mul_assoc, ← mul_zpow, mul_div_cancel₀ _ s0]
    rfl

end w439130.w902588.w880667
