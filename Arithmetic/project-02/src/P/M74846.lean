import P.M06805
import P.M83667

namespace w439130.w705092.Field

theorem w707453 (m : w170950) (n : w151119.w002023) (o : w151119.w947985) : w052580 := by
  intro F K _ _ _ _ g j pos hK ht
  obtain ⟨w658876, ⟨C, hC, hd, e⟩, good⟩ := m F K g j pos hK ht
  refine ⟨⟨e ▸ n F g C pos (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit hC hd, w658876⟩, fun w hw h => ?_⟩
  obtain ⟨O, D, μ, Φ, hO, hD, hd', hΦ, e'⟩ := good w h
  exact o F g _ w O D μ Φ pos hO hw hD hd' hΦ e'

end w439130.w705092.Field
