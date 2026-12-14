import P.M96749

open MeasureTheory
noncomputable section
namespace w439130.w906888.v602443
open w357961 w439130.w906888.w682013

namespace w220848

theorem w512907 {A : v166225} {y : A.M.F} {R : ℕ} (hl : w904492.w327685 y R) (l : ℤ) {a : ℝ}
    (ha : a ∈ Set.Ioc ((l : ℝ) - 1) l) : y.step a = y.step l := by
  rw [hl.1 a, Int.ceil_eq_iff.2 ha]

theorem w228755 {A : v166225} {y : A.M.F} {R : ℕ} (hl : w904492.w327685 y R) (l : ℤ) :
    ∫ a in Set.Ioc ((l : ℝ) - 1) l, -A.v957260 (y.step a) = -A.v957260 (y.step l) := by
  rw [setIntegral_congr_fun measurableSet_Ioc fun a
      ha => by rw [w512907 hl l ha], setIntegral_const]
  simp

end w220848

theorem w740082 : w220848 := by
  intro A y R l hy hl
  have hnn : ∀ a, 0 ≤ -A.v957260 (y.step a) := fun a => neg_nonneg.2 (A.w142242 (hy.2 a))
  calc -A.v957260 (y.step l) = ∫ a in Set.Ioc ((l : ℝ) - 1) l, -A.v957260 (y.step a) :=
        (w220848.w228755 hl l).symm
    _ ≤ ∫ a, -A.v957260 (y.step a) := setIntegral_le_integral (A.w788067 hy).neg
        (Filter.Eventually.of_forall hnn)
    _ = A.D y := by rw [v166225.D, integral_neg]

end w439130.w906888.v602443
