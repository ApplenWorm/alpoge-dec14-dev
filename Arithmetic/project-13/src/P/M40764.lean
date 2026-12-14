import P.M00037

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.Box
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w442791

theorem w103714 (A : v166225) (P : A.w682678) {y : A.M.F} {δ R : ℝ} (hy : w510657 y δ R) : w510657 (A.w420401 P y) δ R :=
  hy.v470658 _ _ _

theorem v011054 (A : v166225) (P : A.w682678) {y z : A.M.F} {R : ℕ} (hy : w904492.w327685 y R) (hz : w904492.w327685 z R) :
    ∫ p, |p.1 - p.2| ∂w560912.w663959 (A.w420401 P (y ⊞₂ z)) (A.w420401 P y ⊞₂ A.w420401 P z) =
      2 * ∑ i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R),
        w919496.rel ((A.w420401 P (y ⊞₂ z)).step (i : ℝ)) ((A.w420401 P y ⊞₂ A.w420401 P z).step (i : ℝ)) := by
  have my : w510657 y 1 R := w438137.2 hy
  have w646542 : w510657 z 1 R := w438137.2 hz
  have hw := w103714 A P (my.box one_pos w646542)
  have hw' := (w103714 A P my).box one_pos (w103714 A P w646542)
  have two : ((2 * R : ℕ) : ℝ) * 1 = (R : ℝ) + R := by push_cast; ring
  rw [w560912.w349975 (by simp only [v166225.w194888, w560912.w115079]),
    w095602 one_pos (r := 2 * R) (fun a => by rw [← hw.1, ← hw'.1])
      (fun a ha => w919496.w644840 (by rw [hw'.w694196.low a (two ▸ ha)]; exact le_top))
      (fun a ha => w919496.w644840 (by rw [hw.2.2 a (two ▸ ha)]; exact bot_le)), one_mul]
  push_cast
  simp only [mul_one]

end w442791

open w442791 in
theorem w320306 (step : w937309) (eq : w963124) : w442791 := by
  intro A y z R P s w971534 w001209 hy hz
  have bound := Finset.sum_le_sum fun i (_ : i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R)) => step A y z R P s i w971534 w001209 hy hz
  rw [← Finset.mul_sum] at bound
  simp only [v011054 A _ hy hz]
  rw [← Finset.mul_sum, Finset.sum_comm, eq A P y z R hy hz, mul_left_comm]
  exact mul_le_mul_of_nonneg_left bound zero_le_two

end w439130.w906888.v602443.Box
