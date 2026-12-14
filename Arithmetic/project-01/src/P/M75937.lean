import P.M97223
import P.M79748

namespace w341306

theorem w918808 : v078632 := by
  intro k A ι _ _ _ _ _ y D t
  obtain ⟨c, B, w858269, d⟩ := w179001.all D t
  refine ⟨c, 2 * B * (c + 1), by positivity, fun φ R r l => w179001.v239065 (by positivity) φ fun a => ?_⟩
  obtain ⟨e, b, h⟩ := w179001.ex t a
  exact h.v078602 w858269 d φ r l

end w341306
