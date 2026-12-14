import P.M26430

namespace w439130.w902588

theorem w336278 : w933844 := by
  intro _ _ hU L Ω _ _ _ t hb N b
  obtain ⟨hpos, ⟨w, w627839, hw⟩, -⟩ := hU L Ω t hb N b
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at hw
    simp [w553964] at hw
    linarith
  refine ⟨w, hw0, fun b' hb' hs => ?_⟩
  rw [hs w w627839, hb'] at hw
  simp [w553964] at hw
  linarith

end w439130.w902588
