import P.M92971
import P.M48310
import P.M64806
set_option autoImplicit false
open Polynomial Filter IntermediateField
noncomputable section
namespace w744256
open w570065
theorem w570065.w894305 (K : w955610.v896959) (a : K.F) : v154339 a = Height.logHeight₁ a / Module.finrank ℚ K.F := by
  rw [Height.logHeight₁_eq_logHeight, Height.logHeight_swap, ← w955610.w466653]
  exact congrArg w955610.v818239 (funext fun i => by fin_cases i <;> rfl)
theorem w570065.w221347 (a b : w340002) : v154339 (a * b) ≤ v154339 a + v154339 b := by
  have k (K : w955610.v896959) (a b : K.F) : v154339 (a * b : K.F) ≤ v154339 a + v154339 b := by
    rw [w570065.w894305, w570065.w894305, w570065.w894305, ← add_div]
    exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le a b) (Nat.cast_nonneg _)
  exact k (.gen ![a, b]) ⟨a, w955610.v896959.w551681 ![a, b] 0⟩ ⟨b, w955610.v896959.w551681 ![a, b] 1⟩
theorem w570065.w245741 (a : w340002) (m : ℤ) : v154339 (a ^ m) = m.natAbs * v154339 a := by
  have p := w570065.w894305 (.gen ![a])
  exact (p (⟨a, w955610.v896959.w551681 ![a] 0⟩ ^ m)).trans (by rw [Height.logHeight₁_zpow, mul_div_assoc, ← p])
end w744256
