import P.M84814
import P.M18111

namespace w439130.w658736
open w387988

def w592345 (d n : ℕ) : ℕ := 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2)

theorem w897224 : w155440 w592345 =
    fun d m => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72 := by
  funext d m
  rw [w155440, w592345, w865801, add_assoc (36 * m)]

theorem w164333 : w816832 w592345 =
    fun d m => 2 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (3 * m + 9) ^ 2) + 15 := by
  funext d m
  rw [w816832, w592345, w108976, add_assoc (3 * m)]

theorem w882926 (d t : ℕ) : w351061.w725609 d (1 / ((t : ℝ) + 1)) (w592345 d t) := by
  rw [w592345]
  exact w078010.w681638 d t

theorem w408426 : ∀ C, (C = fun d m : ℕ => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72) →
    w482761 C ∧ w547942 C ∧ w405191 C := fun C hC => by
  rw [hC, ← w897224]
  exact ⟨(w664660 _ w882926).1, (w664660 _ w882926).2,
    (w566074 _ w882926).1⟩

theorem w218065 :
    w336582 fun d m => 2 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (3 * m + 9) ^ 2) + 15 := by
  rw [← w164333]
  exact (w566074 _ w882926).2

end w439130.w658736
