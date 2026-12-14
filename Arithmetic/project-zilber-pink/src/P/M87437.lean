import P.M14099
import P.M50924

namespace w439130.w906888
open Module

theorem w438194 : w309022 := by
  intro wide reduced F _ _
  rcases Nat.lt_or_ge (finrank ℚ F) 2 with h | h
  · exact w578462 (by have := Module.finrank_pos (R := ℚ) (M := F); omega)
  · exact w070955 wide reduced h

end w439130.w906888
