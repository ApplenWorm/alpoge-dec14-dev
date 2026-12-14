module

public import P.M78254

@[expose] public section

namespace w387988

open PeriodPair

private theorem w947323 (L : PeriodPair) {e : ℂ}
    (h₁ : 4 * e ^ 3 - L.g₂ * e - L.g₃ = 0) (h₂ : 6 * e ^ 2 - L.g₂ / 2 = 0) :
    w027482 L = 0 := by
  have hg₂ : L.g₂ = 12 * e ^ 2 := by linear_combination -2 * h₂
  have hg₃ : L.g₃ = -8 * e ^ 3 := by linear_combination -h₁ - e * hg₂
  rw [w027482, hg₂, hg₃]
  ring

theorem w938319 : w244602 := by
  intro w177808 w065240 L z
  refine ⟨fun hz => ?_, fun hz w320510 => ?_, fun w320510 => ?_⟩
  · have hP : meromorphicOrderAt L.weierstrassP z = ((-2 : ℤ) : WithTop ℤ) := by
      rw [L.order_weierstrassP z hz]
      rfl
    rw [← L.deriv_weierstrassP]
    exact meromorphicOrderAt_deriv_eq_sub_one (by norm_num) hP
  · have han := L.analyticOnNhd_derivWeierstrassP z hz
    have h0 : L.derivWeierstrassP z = 0 := ((w177808 L).2 z hz).2 w320510
    have w713276 : 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 ≠ 0 := fun h =>
      (w177808 L).1 <| w947323 L
        (by rw [← L.derivWeierstrassP_sq z hz, h0, zero_pow two_ne_zero]) h
    rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0
      ((w065240 L z hz).2.deriv ▸ w713276)]
    rfl
  · have hz : z ∉ L.lattice := fun hz => w320510 (by rw [two_mul]; exact add_mem hz hz)
    have han := L.analyticOnNhd_derivWeierstrassP z hz
    rw [han.meromorphicOrderAt_eq,
      han.analyticOrderAt_eq_zero.mpr (mt ((w177808 L).2 z hz).1 w320510)]
    rfl

end w387988
