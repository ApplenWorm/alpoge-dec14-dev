import P.M54798

noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w560388

theorem w335872 : w411148 := by
  intro L _ x y h
  obtain ⟨hxy, hyx⟩ := h
  ext a
  have h₁ := hxy a
  have h₂ := hyx a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end w439130.w906888.w565755.v084879
