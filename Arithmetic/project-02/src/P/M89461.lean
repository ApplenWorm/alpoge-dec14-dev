import P.M26430
import P.M44677

namespace w439130.w902588

open Module

theorem w064436 : w263096 := by
  intro _ hM hB L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' W hν hν'
  have hfin : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, w217862⟩ := w621096 W
  have w671714 : w092911 ν (Submodule.span Ω (Set.range (v929462 W))) := by rw [w217862]; exact hν
  have w964671 : w092911 ν' (Submodule.span Ω (Set.range (v929462 W))) := by rw [w217862]; exact hν'
  have h1 := hB L Ω t hb V V' V'' ν (finrank Ω W) (v929462 W) w671714 hi
  have h2 := hB L Ω t hb V V' V'' ν' (finrank Ω W) (v929462 W) w964671 hi
  have hML := hM L Ω t hb
  refine ⟨v114827.map₂ hML.both (fun x y => x - y) (by simp) h1.1 h2.1, ?_⟩
  unfold w180682
  rw [← hML.w327158.v121055 hML.both h1.1 h2.1]
  rfl

end w439130.w902588
