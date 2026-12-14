import P.M00017

open scoped LaurentSeries

namespace w439130.w705092.w541206

variable {R : Type} [CommRing R]

theorem w752861 (a : R) : algebraMap R R⸨X⸩ a = HahnSeries.single 0 a := by
  first
    | rfl
    | (rw [HahnSeries.algebraMap_apply']; simp [HahnSeries.C_apply])
    | simp [HahnSeries.algebraMap_apply', HahnSeries.C_apply]

theorem w075639 (a : R) (y : R⸨X⸩) : a • y = algebraMap R R⸨X⸩ a * y := by
  rw [w752861, HahnSeries.single_zero_mul_eq_smul]

theorem w806388 (A : Subalgebra R R⸨X⸩) (a : R) {y : R⸨X⸩} (hy : y ∈ A) : a • y ∈ A := by
  rw [w075639]
  exact A.mul_mem (A.algebraMap_mem a) hy

theorem w825002 (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (a : R) (y : R⸨X⸩) : Φ (a • y) = a • Φ y := by
  rw [w075639, w075639, map_mul, AlgEquiv.commutes]

end w439130.w705092.w541206
