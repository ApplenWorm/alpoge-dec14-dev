module

public import P.M11189

@[expose] public section

namespace w439130.w611278.v276569

private lemma w587929 {A : Type} [CommRing A] {x : A}
    (hx : IsSMulRegular A x) : x ∈ nonZeroDivisors A :=
  mem_nonZeroDivisors_iff_right.mpr fun y hy ↦
    hx.right_eq_zero_of_smul (by rw [smul_eq_mul, mul_comm, hy])

theorem w438734 : w670605 := by
  intro A _ a b ha hb hdvd z ⟨u, m, hu⟩ ⟨v, n, w573381⟩
  have hinj : Function.Injective (algebraMap A (Localization.Away (a * b))) :=
    IsLocalization.injective _
      (Submonoid.powers_le.mpr (w587929 (ha.mul hb)))
  obtain ⟨t, rfl, -⟩ := hdvd m n u v <| hinj <| by
    rw [map_mul, map_mul, ← hu, ← w573381]
    ring
  have hunit : IsUnit (algebraMap A (Localization.Away (a * b)) (a ^ m)) :=
    map_pow (algebraMap A (Localization.Away (a * b))) a m ▸
      (IsLocalization.Away.isUnit_of_dvd (a * b) (dvd_mul_right a b)).pow m
  refine ⟨t, hunit.mul_left_inj.mp ?_⟩
  rw [hu, map_mul]
  exact mul_comm _ _

end w439130.w611278.v276569
