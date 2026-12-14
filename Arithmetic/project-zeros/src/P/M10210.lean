module

public import P.M45919
public import P.M52287

@[expose] public section

noncomputable section

namespace w920300.w403676.w978382.w738830

open w357961 w357961.v746865 w357961.w904492 w903466

theorem w194272 {A : v746865} {z : A.M.F} {R : ℕ} (hz : w327685 z R) :
    w322504.w553964 (z.step 1) + 1 - w322504.w553964 (z.step 0) ≤ w225675 z ^ 2 := by
  classical
  obtain ⟨hc, -, -⟩ := hz
  have w107972 : ∀ S : A.M.Sub Unit, w357961.val S = w322504.w553964 S := fun S => w322504.w230914 S
  have w749115 : w357961.v296260 (A.M.Sub Unit) = 1 := by
    rw [w357961.v296260, w107972, w113337.w038050 A Unit]
    simp
  have h1 : w322504.w553964 (z.step 1) = z.v008408.real (Set.Ici 1) := by
    rw [w560912.w212221, w107972]
  have h0 : ∀ ε : ℝ, 0 < ε → ε < 1 → 1 - w322504.w553964 (z.step 0) = z.v008408.real (Set.Iio (-1 + ε)) := by
    intro ε hε hε'
    have hce : ⌈(-1 + ε : ℝ)⌉ = 0 := by
      rw [Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [w560912.w600026, w749115, hc (-1 + ε), hce, Int.cast_zero, w107972]
  have hsq : MeasureTheory.Integrable (fun a : ℝ => a ^ 2) z.v008408 := (w560912.w292617 z).integrable_sq
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 →
      z.v008408.real (Set.Ici 1) + (1 - ε) ^ 2 * z.v008408.real (Set.Iio (-1 + ε)) ≤ w225675 z ^ 2 := by
    intro ε hε hε'
    rw [w560912.w748461]
    have hI1 : MeasureTheory.Integrable ((Set.Ici (1 : ℝ)).indicator (1 : ℝ → ℝ)) z.v008408 :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici
    have hI2 : MeasureTheory.Integrable ((Set.Iio (-1 + ε)).indicator (1 : ℝ → ℝ)) z.v008408 :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Iio
    rw [← MeasureTheory.integral_indicator_one measurableSet_Ici,
      ← MeasureTheory.integral_indicator_one measurableSet_Iio, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add hI1 (hI2.const_mul _)]
    refine MeasureTheory.integral_mono (hI1.add (hI2.const_mul _)) hsq fun a => ?_
    simp only [Set.indicator, Pi.one_apply, Set.mem_Ici, Set.mem_Iio]
    split_ifs with ha hb hb
    · linarith
    · nlinarith
    · nlinarith
    · nlinarith [sq_nonneg a]
  have hB : 0 ≤ 1 - w322504.w553964 (z.step 0) := by
    rw [h0 (1 / 2) (by norm_num) (by norm_num)]
    exact MeasureTheory.measureReal_nonneg
  rw [h1]
  set B := 1 - w322504.w553964 (z.step 0) with w332491
  by_contra hlt
  push Not at hlt
  set δ := z.v008408.real (Set.Ici 1) + B - w225675 z ^ 2 with hδ
  have w522544 : 0 < δ := by
    rw [hδ]
    linarith
  set ε := min (1 / 2 : ℝ) (δ / (4 * (B + 1))) with w262948
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos w522544 (by linarith))
  have w316566 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have w841213 : ε * (B + 1) ≤ δ / 4 := by
    have := min_le_right (1 / 2 : ℝ) (δ / (4 * (B + 1)))
    rw [← w262948] at this
    calc ε * (B + 1) ≤ δ / (4 * (B + 1)) * (B + 1) := mul_le_mul_of_nonneg_right this (by linarith)
      _ = δ / 4 := by field_simp
  have hk := key ε hε0 w316566
  rw [← h0 ε hε0 w316566] at hk
  have w574739 : (1 - 2 * ε) * B ≤ (1 - ε) ^ 2 * B := by nlinarith [mul_nonneg (sq_nonneg ε) hB]
  nlinarith

end w920300.w403676.w978382.w738830
