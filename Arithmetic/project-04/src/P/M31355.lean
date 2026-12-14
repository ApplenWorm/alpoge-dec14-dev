module
public import P.M39924
public import P.M85366
public import P.M96531

@[expose] public section

namespace w387988.v622112

open NumberField Module Real

theorem w155944 : w118550 := by
  intro F _ _
  have hN : (discr F).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero F)
  have key := w048263 hN fun l hl => by
    rw [← absNorm_differentIdeal F (𝓞 F)]
    exact w644044 hl
  have habs : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [habs]
  exact key

end w387988.v622112
