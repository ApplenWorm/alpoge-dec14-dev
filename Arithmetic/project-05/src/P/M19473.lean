import P.M67362
import P.M58054
import P.M66607
import P.M26577
import P.M91305
import P.M49628
import P.M75414

namespace w439130.v298554
open w351061

theorem w340336 (d t : ℕ) : w588642 d (1 / (t + 1)) (w636332 d t) ∧
    w636332 d t < w719260 3 (10 ^ 5 * 2 ^ d * (t + 2)) :=
  w125822 w949381.v686540.w244005 w213371 w742652 (w510671 w013159) d t

theorem w555303 (d t : ℕ) : w588642 d (1 / (t + 1)) (w719260 3 (10 ^ 5 * 2 ^ d * (t + 2)) : ℕ) :=
  fun F _ _ hF x h0 h1 => ((w340336 d t).1 F hF x h0 h1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (w340336 d t).2.le) (zero_le_one.trans (v896959.w421693 F))))

theorem w467717 (n : ℕ) : w481361 (1 / (n + 1)) (w719260 4 (2 * 10 ^ 5 * (n + 2)) : ℕ) :=
  w586801 w949381.v686540.w244005 w213371 w742652 (w510671 w013159) w767240 n

end w439130.v298554
