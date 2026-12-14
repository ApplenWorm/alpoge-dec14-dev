import Mathlib

open scoped LaurentSeries

namespace w439130.w705092.w151119.w438592.w643926.w876944

variable {R : Type} [CommRing R]

private lemma v544131 (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]

private noncomputable def w106841 (f : R⸨X⸩) : R⸨X⸩ :=
  HahnSeries.single (1 : ℤ) (1 : R) * LaurentSeries.derivative R f

private lemma w209028 (f : R⸨X⸩) (n : ℤ) : (w106841 f).coeff n = (n : R) * f.coeff n := by
  rw [w106841, HahnSeries.coeff_single_mul, one_mul, v544131]
  simp

private lemma w376812 (f : R⸨X⸩) : (w106841 f).support ⊆ f.support := by
  intro n hn
  rw [HahnSeries.mem_support] at hn ⊢
  intro h
  apply hn
  rw [w209028, h, mul_zero]

private lemma w330580 (f g : R⸨X⸩) : w106841 (f * g) = w106841 f * g + f * w106841 g := by
  ext n
  rw [HahnSeries.coeff_add, w209028,
    HahnSeries.coeff_mul_left' f.isPWO_support (w376812 f),
    HahnSeries.coeff_mul_right' g.isPWO_support (w376812 g), HahnSeries.coeff_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w842588 hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [w209028, w209028, ← hij.2.2]
  push_cast
  ring

private lemma w970837 (f : R⸨X⸩) :
    LaurentSeries.derivative R f = HahnSeries.single (-1 : ℤ) (1 : R) * w106841 f := by
  rw [w106841, ← mul_assoc, HahnSeries.single_mul_single]
  simp

theorem v269615 (f g : R⸨X⸩) :
    LaurentSeries.derivative R (f * g) =
      LaurentSeries.derivative R f * g + f * LaurentSeries.derivative R g := by
  rw [w970837 (f * g), w330580, w970837 f, w970837 g]
  ring

end w439130.w705092.w151119.w438592.w643926.w876944
