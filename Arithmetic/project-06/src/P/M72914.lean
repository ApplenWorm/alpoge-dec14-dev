import P.M37040
import P.M87598

namespace w439130.w660845

theorem w628744 : w210951 := by
  intro n F _ _ A t L hA _ hL ht
  have h0 : 0 ≤ L := le_trans (Real.log_nonneg (le_max_left 1 _)) (hL 0)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine (w845435.w566735 hA hL ht).trans ?_
  nlinarith

end w439130.w660845
