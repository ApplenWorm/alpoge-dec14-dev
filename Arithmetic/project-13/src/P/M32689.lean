import P.M44110
import P.M88122
import P.M45441
import P.M69642

namespace w439130.E.v208099.w727035.w848598
open w357961 w439130.E w439130.E.v208099 w903466

theorem w452069 : w136284 := by
  intro _ _ w468990 hNM
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' hy hy' w946270 w454888 hF hcard
  have h2 := (w468990 S Z a b y y' e e' p m m' m'' hy hy' w946270 w454888 hF hcard).2
  have hm0 : 0 ≤ m := by
    obtain ⟨B, hB, -⟩ := hy
    exact (Nat.cast_nonneg _).trans hB
  have w227465 : 0 ≤ m' := by
    obtain ⟨B, hB, -⟩ := hy'
    exact (Nat.cast_nonneg _).trans hB
  have w275207 : 0 ≤ S.w456622 := by
    have hD : 0 ≤ S.w806956 := (d.w285291 w946270.1).trans w946270.2.2
    unfold w143928.w456622
    exact div_nonneg (mul_nonneg (by norm_num)
        (add_nonneg hD (mul_nonneg S.hA.nonneg (by positivity))))
      S.w890138.le
  have w895458 := (hNM S Z a y e p m m'' hy hF (by linarith)).2.2
  have w628554 := (hNM S Z b y' e' p m' m'' hy' hF (by linarith)).2.2
  have w728137 : |y.v463997 * y'.v463997| ≤ e * e' := by
    rw [abs_mul]
    exact mul_le_mul w895458 w628554 (abs_nonneg _) ((abs_nonneg _).trans w895458)
  rw [w560912.w401340 (show w357961.v296260 (A.M.Sub Unit) = 1 from A.mass)]
  have a1 := abs_le.mp h2
  have a2 := abs_le.mp w728137
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

end w439130.E.v208099.w727035.w848598
