import P.M89399
import P.M74846
import P.M79700
import P.M28157

namespace w439130.w705092
open w541206.v476208 (v205952)

theorem Field.w776098 : Field.w052580 :=
  Field.w707453 (Field.w652370.top v205952 v746865.w477828).1 (w151119.w652370.w183245 v205952)
    (w151119.w652370.w150752 v205952 (w151119.w652370.w183245 v205952))

theorem w507707 (s g : ℕ) (pos : 0 < g) (le : g ≤ s) :
    w951758 g s (1 / (s + 1)) (w906611 22 s + 4 * s + 2 * s * ((4 * g + 2) ^ 4).factorial) :=
  (Field.w652370.top v205952 v746865.w477828).2 Field.w776098 g s _ _ pos (by positivity)
    (div_le_one_of_le₀ (by linarith [s.cast_nonneg (α := ℝ)]) (by positivity)) (w485762 s g pos le)

end w439130.w705092
