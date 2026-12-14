module

public import P.M80458
public import P.M52114
public import P.M68071

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace w920300.w485868
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w986147 (w : v690086.w178017 L) {Γ : Type} {Y : w131897 → Γ} (hY : Loc Y) {T : ℝ} (hT : 10 ^ 8 ≤ T)
    (hH : w357961.w080701.H Y ≤ T ^ (1 / 4 : ℝ)) : w682062 w.toExt (Real.sqrt T) (T ^ 3)⁻¹ (w851296 w.W Y) := by
  have w404670 : 0 < T := lt_of_lt_of_le (by norm_num) hT
  let a : ℝ≥0 := ⟨Real.sqrt T, Real.sqrt_nonneg T⟩
  have ha0 : 0 < a := by
    change (0 : ℝ) < Real.sqrt T
    exact Real.sqrt_pos.mpr w404670
  have w404379 : (a : ℝ) ^ 2 = T := Real.sq_sqrt w404670.le
  refine ⟨(w851296 w.W Y).v311397 a, w199992 a _, ?_⟩
  have hd := w523772.w386026 (w432732 (W := w.W) hY) (le_refl (w225675 (w851296 w.W Y))) ha0 (k := 20) (by norm_num)
  have hn : w225675 (w851296 w.W Y) ^ 2 = w357961.w080701.H Y := w761826 hY
  rw [w404379, hn] at hd
  set u := T ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos w404670 _
  have w265392 : u ^ 4 = T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  have w850548 : (100 : ℝ) ≤ u := by
    have h4 : (100 : ℝ) ^ 4 ≤ u ^ 4 := by rw [w265392]; linarith
    exact (pow_le_pow_iff_left₀ (by norm_num) hu0.le (by norm_num)).mp h4
  set v := u⁻¹ with w573381
  have w961853 : 0 < v := inv_pos.mpr hu0
  have huv : u * v = 1 := mul_inv_cancel₀ hu0.ne'
  have w726697 : v ≤ 1 / 100 := by
    rw [w573381, one_div]
    exact inv_anti₀ (by norm_num) w850548
  have w152520 : 0 ≤ w357961.w080701.H Y := by rw [← hn]; positivity
  set q := 2 * ((20 : ℕ) : ℝ) * w357961.w080701.H Y / T with hq
  have w190203 : 0 ≤ q := by rw [hq]; positivity
  have hqv : q ≤ 40 * v ^ 3 := by
    rw [hq, ← w265392, div_le_iff₀ (by positivity)]
    have : 40 * v ^ 3 * u ^ 4 = 40 * u * (u * v) ^ 3 := by ring
    rw [this, huv]
    push_cast
    nlinarith
  have w121752 : q ^ 20 ≤ (40 * v ^ 3) ^ 20 := pow_le_pow_left₀ w190203 hqv 20
  have hsq : dist (w851296 w.W Y) ((w851296 w.W Y).v311397 a) ^ 2 ≤ ((T ^ 3)⁻¹) ^ 2 := by
    have w933533 : (T ^ 3)⁻¹ = v ^ 12 := by
      rw [← w265392, w573381]
      ring
    have w137697 : T * q ^ 20 ≤ v ^ 24 := by
      calc T * q ^ 20 ≤ u ^ 4 * (40 * v ^ 3) ^ 20 := by
              rw [← w265392]; exact mul_le_mul_of_nonneg_left w121752 (by positivity)
        _ = (u * v) ^ 4 * (40 ^ 20 * v ^ 32) * v ^ 24 := by ring
        _ ≤ 1 * 1 * v ^ 24 := by
              rw [huv, one_pow]
              gcongr
              calc (40 : ℝ) ^ 20 * v ^ 32 ≤ 40 ^ 20 * (1 / 100) ^ 32 := by gcongr
                _ ≤ 1 := by norm_num
        _ = v ^ 24 := by ring
    rw [w933533]
    calc dist (w851296 w.W Y) ((w851296 w.W Y).v311397 a) ^ 2 ≤ T * q ^ 20 := hd
      _ ≤ v ^ 24 := w137697
      _ = (v ^ 12) ^ 2 := by ring
  have hpos : 0 ≤ (T ^ 3)⁻¹ := by positivity
  exact (pow_le_pow_iff_left₀ dist_nonneg hpos (by norm_num : (2 : ℕ) ≠ 0)).mp hsq

end w920300.w485868

end
