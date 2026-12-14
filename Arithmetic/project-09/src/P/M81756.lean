import P.M44110

namespace w439130.E.v208099.w727035.w147510
open w439130.E w439130.E.v208099

theorem w127896 : w147510 := by
  intro A d n S σ _ _ Z w y e p m f w568150 hL hc h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP w982678 E hE => ?_⟩
  rw [hc P hP]
  exact ((hL P hP).dist_le_mul _ _).trans (by simpa using h P hP w982678 E hE)

theorem w111385 : w469279 := fun _ _ => w127896

end w439130.E.v208099.w727035.w147510
