import P.M44110

open scoped NNReal

namespace w439130.E.v208099.w727035.w135607
open w357961 w439130.E w439130.E.v208099

theorem w906312 : w988598 := by
  intro A d y R g hF hI
  exact ⟨hF.v481252 g, w357961.w075803.w352097.w028290 hI g, d.w316874 g hF⟩

theorem w466899 : w415136 := by
  intro A d y R k hF hI
  refine ⟨hF.smul _, hI.smul k, le_of_eq ?_⟩
  have h := d.w179796 (k : ℝ≥0) 0 y
  rw [w357961.w560912.w352774] at h
  rw [h, NNReal.coe_natCast]

theorem w740749 : w988937 := fun _ _ => w906312

theorem w661568 : w374403 := fun _ _ => w466899

end w439130.E.v208099.w727035.w135607
