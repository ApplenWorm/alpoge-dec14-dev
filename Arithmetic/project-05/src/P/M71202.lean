module
public import P.M96274

@[expose] public section

namespace w387988

open w804548

theorem w432796 : w746028 := by
  intro F _ _ x _
  have hx : ![x 0, x 1] = x := by
    ext i
    fin_cases i <;> rfl
  rw [w351061.ht, w433031, v449027, Height.logHeight₁_div_eq_logHeight, hx]

end w387988
