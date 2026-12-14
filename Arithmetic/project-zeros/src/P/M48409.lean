module

public import P.M80458
public import P.M89077
public import P.M27767
public import P.M56492

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w614937
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w343967 (E : w541013 L) (k : ℕ) {w u v u' : E.w.W.M.F} (hw : w.v463997 = 0) (hu : u.v463997 = 0)
    (w573381 : v.v463997 = 0) (hu' : u'.v463997 = 0) {ε : ℝ} (hwn : w225675 w ≤ E.Z) (w865778 : w225675 v ≤ E.Z)
    (w418967 : w530770 (E.S.v040221 u) (E.S.v040221 v) ≤ (E.Z ^ (2 * k + 6))⁻¹) (huv : -ε ≤ w530770 u v) (hwv : -ε ≤ w530770 w v)
    (hdist : dist (u ⊞₂ v) u' ≤ ε) (hε : ε ≤ (E.Z ^ (2 * k + 6))⁻¹) (hβ : E.Z ^ (2 * k + 6) ≤ E.g.β) :
    E.S.b w (E.S.v885041 (E.A • u)) ≤ E.S.b w (E.S.v885041 (E.A • u')) + E.g.β * (E.Z ^ k)⁻¹ := by
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : 0 < E.Z := by linarith
  have w814361 : 0 < E.g.β := E.g.w751549
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := by
    unfold w541013.A
    rw [Real.coe_toNNReal _ (by positivity)]
  have w508645 : (E.A • u).v463997 = 0 := by rw [w560912.w064075, hu, mul_zero]
  have w917482 : (E.A • v).v463997 = 0 := by rw [w560912.w064075, w573381, mul_zero]
  have w460291 : (E.A • u').v463997 = 0 := by rw [w560912.w064075, hu', mul_zero]
  have w066454 : (E.A • u ⊞₂ E.A • v).v463997 = 0 := by rw [w560912.w115079, w508645, w917482, add_zero]
  have h1 := w920300.w379801.w590532 E.S.res hw w508645 w917482
  have h2 := w883580.w476720 E.S.v485645 hw hw w066454 w460291
  rw [dist_self, zero_mul, add_zero, ← w903466.w658576, w903466.v039638] at h2
  have w640354 : (E.S.res.w420401 (E.A • u)).w219048 = E.A • E.S.v040221 u := by
    rw [w883580.Field.w507421.w817772, w883580.w738729]
    rw [w560912.w064075, (w883580.Field.w507421.w194888 _ u).1, hu, mul_zero]
  have hrv : (E.S.res.w420401 (E.A • v)).w219048 = E.A • E.S.v040221 v := by
    rw [w883580.Field.w507421.w817772, w883580.w738729]
    rw [w560912.w064075, (w883580.Field.w507421.w194888 _ v).1, w573381, mul_zero]
  rw [w640354, hrv, w903466.w335579, w903466.w335579, w903466.w659468, w903466.w889675, hA] at h1
  rw [hA] at h2
  set a : ℝ := E.g.β * E.Z with ha
  set w973183 : ℝ := E.Z ^ k with w286487
  set zp : ℝ := E.Z ^ (2 * k + 6) with w079950
  have w762892 : 1 ≤ w973183 := one_le_pow₀ (by linarith)
  have w042980 : zp = w973183 ^ 2 * E.Z ^ 6 := by
    rw [w079950, w286487, ← pow_mul, ← pow_add]; ring_nf
  have hZ2 : (32 : ℝ) ≤ E.Z ^ 2 := by
    calc (32 : ℝ) ≤ 100 ^ 2 := by norm_num
      _ ≤ E.Z ^ 2 := pow_le_pow_left₀ (by norm_num) w512847 2
  have w448580 : (4 : ℝ) ≤ E.Z ^ 4 := by
    calc (4 : ℝ) ≤ 100 ^ 4 := by norm_num
      _ ≤ E.Z ^ 4 := pow_le_pow_left₀ (by norm_num) w512847 4
  have w135167 : (4 : ℝ) ≤ E.Z ^ 5 := by
    calc (4 : ℝ) ≤ 100 ^ 5 := by norm_num
      _ ≤ E.Z ^ 5 := pow_le_pow_left₀ (by norm_num) w512847 5
  have w810743 : 32 * E.Z ^ 4 ≤ E.Z ^ 6 := by
    have := mul_le_mul_of_nonneg_left hZ2 (pow_pos w019127 4).le
    calc 32 * E.Z ^ 4 = E.Z ^ 4 * 32 := by ring
      _ ≤ E.Z ^ 4 * E.Z ^ 2 := this
      _ = E.Z ^ 6 := by ring
  have w019326 : 4 * E.Z ^ 2 ≤ E.Z ^ 6 := by
    have := mul_le_mul_of_nonneg_left w448580 (pow_pos w019127 2).le
    calc 4 * E.Z ^ 2 = E.Z ^ 2 * 4 := by ring
      _ ≤ E.Z ^ 2 * E.Z ^ 4 := this
      _ = E.Z ^ 6 := by ring
  have w081952 : 4 * E.Z ≤ E.Z ^ 6 := by
    have := mul_le_mul_of_nonneg_left w135167 w019127.le
    calc 4 * E.Z = E.Z * 4 := by ring
      _ ≤ E.Z * E.Z ^ 5 := this
      _ = E.Z ^ 6 := by ring
  have w091395 := mul_le_mul_of_nonneg_right w762892 (pow_pos w019127 6).le
  have w207459 : 0 < zp := by positivity
  have w886568 : 0 < zp⁻¹ := inv_pos.2 w207459
  have w527605 : 1 ≤ E.g.β * zp⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ w207459]; linarith
  have hε0 : -ε ≤ ε := by
    have := dist_nonneg (x := u ⊞₂ v) (y := u'); linarith
  have w602207 : 0 ≤ w225675 w := w903466.w603083 w
  have w617985 : 0 ≤ w225675 v := w903466.w603083 v
  have ha0 : 0 < a := by positivity
  set D := 2 * (a * a * w530770 (E.S.v040221 u) (E.S.v040221 v) - a * a * w530770 u v + 2 * (a * w225675 v)) with hD
  have hD1 : D ≤ 4 * (a * a) * zp⁻¹ + 4 * a * E.Z := by
    have e1 : a * a * w530770 (E.S.v040221 u) (E.S.v040221 v) ≤ a * a * zp⁻¹ := mul_le_mul_of_nonneg_left w418967 (by positivity)
    have e2 : -(a * a * w530770 u v) ≤ a * a * zp⁻¹ := by
      have := mul_le_mul_of_nonneg_left huv (by positivity : (0 : ℝ) ≤ a * a)
      nlinarith [mul_le_mul_of_nonneg_left hε (by positivity : (0 : ℝ) ≤ a * a)]
    have w694113 : a * w225675 v ≤ a * E.Z := mul_le_mul_of_nonneg_left w865778 ha0.le
    linarith
  have w750152 : E.Z ^ 2 * D ≤ 8 * E.g.β ^ 2 * E.Z ^ 4 * zp⁻¹ := by
    have w033666 : 4 * a * E.Z ≤ 4 * (a * a) * zp⁻¹ := by
      have : a * E.Z ≤ a * E.Z * (E.g.β * zp⁻¹) := le_mul_of_one_le_right (by positivity) w527605
      have w574061 : a * E.Z * (E.g.β * zp⁻¹) = a * a * zp⁻¹ := by rw [ha]; ring
      linarith
    have := mul_le_mul_of_nonneg_left (hD1.trans (by linarith : 4 * (a * a) * zp⁻¹ + 4 * a * E.Z ≤
      8 * (a * a) * zp⁻¹)) (sq_nonneg E.Z)
    calc E.Z ^ 2 * D ≤ E.Z ^ 2 * (8 * (a * a) * zp⁻¹) := this
      _ = 8 * E.g.β ^ 2 * E.Z ^ 4 * zp⁻¹ := by rw [ha]; ring
  have hsq : w225675 w * Real.sqrt D ≤ E.g.β * w973183⁻¹ / 2 := by
    have hY : 0 ≤ E.g.β * w973183⁻¹ / 2 := by positivity
    have w669210 : w225675 w * Real.sqrt D ≤ Real.sqrt (E.Z ^ 2 * D) := by
      rcases le_or_gt D 0 with hD0 | hD0
      · rw [Real.sqrt_eq_zero_of_nonpos hD0, mul_zero]; exact Real.sqrt_nonneg _
      · rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq w019127.le]
        exact mul_le_mul_of_nonneg_right hwn (Real.sqrt_nonneg _)
    refine w669210.trans ?_
    rw [show E.g.β * w973183⁻¹ / 2 = Real.sqrt ((E.g.β * w973183⁻¹ / 2) ^ 2) from (Real.sqrt_sq hY).symm]
    refine Real.sqrt_le_sqrt (w750152.trans ?_)
    rw [w042980]
    have w312580 : 0 < w973183 := by linarith
    rw [div_pow, mul_pow, inv_pow, mul_inv]
    rw [show 8 * E.g.β ^ 2 * E.Z ^ 4 * ((w973183 ^ 2)⁻¹ * (E.Z ^ 6)⁻¹) = E.g.β ^ 2 * (w973183 ^ 2)⁻¹ * (8 * E.Z ^ 4 / E.Z ^ 6) by
      field_simp]
    rw [show E.g.β ^ 2 * (w973183 ^ 2)⁻¹ / 2 ^ 2 = E.g.β ^ 2 * (w973183 ^ 2)⁻¹ * (1 / 4) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have w239942 : a * ε ≤ E.g.β * w973183⁻¹ / 4 := by
    have : a * ε ≤ a * zp⁻¹ := mul_le_mul_of_nonneg_left hε ha0.le
    refine this.trans ?_
    rw [ha, w042980]
    have w312580 : 0 < w973183 := by linarith
    rw [show E.g.β * E.Z * (w973183 ^ 2 * E.Z ^ 6)⁻¹ = E.g.β * w973183⁻¹ * (E.Z / (w973183 * E.Z ^ 6)) by field_simp]
    rw [show E.g.β * w973183⁻¹ / 4 = E.g.β * w973183⁻¹ * (1 / 4) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have w667311 : w225675 w * (a * dist (u ⊞₂ v) u') ≤ E.g.β * w973183⁻¹ / 4 := by
    have : w225675 w * (a * dist (u ⊞₂ v) u') ≤ E.Z * (a * zp⁻¹) :=
      mul_le_mul hwn (mul_le_mul_of_nonneg_left (hdist.trans hε) ha0.le) (by positivity) w019127.le
    refine this.trans ?_
    rw [ha, w042980]
    have w312580 : 0 < w973183 := by linarith
    rw [show E.Z * (E.g.β * E.Z * (w973183 ^ 2 * E.Z ^ 6)⁻¹) = E.g.β * w973183⁻¹ * (E.Z ^ 2 / (w973183 * E.Z ^ 6)) by
      field_simp]
    rw [show E.g.β * w973183⁻¹ / 4 = E.g.β * w973183⁻¹ * (1 / 4) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have w602327 : -(a * w530770 w v) ≤ a * ε := by
    have := mul_le_mul_of_nonneg_left hwv ha0.le
    linarith only [this]
  have w860464 : E.S.b w (E.S.v885041 (E.A • u)) + a * w530770 w v - w225675 w * Real.sqrt D ≤
      E.S.b w (E.S.v885041 (E.A • (u ⊞₂ v))) := by
    rw [w903466.w658576]; exact h1
  have h2' : E.S.b w (E.S.v885041 (E.A • (u ⊞₂ v))) - E.S.b w (E.S.v885041 (E.A • u')) ≤
      w225675 w * (a * dist (u ⊞₂ v) u') := (abs_sub_le_iff.1 h2).1
  linarith only [w860464, h2', hsq, w239942, w667311, w602327]

end w920300.w541013.w614937

end
