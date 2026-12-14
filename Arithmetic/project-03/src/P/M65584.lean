import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

theorem w787866 : w122016 := by
  intro w729143 w941219 F K _ _ _ _ hK
  obtain ⟨t, ht, -⟩ := hK.1
  have w846707 : t ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  obtain ⟨G⟩ := w729143 F K t w846707
  obtain ⟨C, -, -, hC, -⟩ := w941219 F K t G hK ht
  exact ⟨C, hC⟩

end w439130.w285463
