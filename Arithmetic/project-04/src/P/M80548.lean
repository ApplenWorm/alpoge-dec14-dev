import P.M19671
import P.M38166
set_option autoImplicit false

namespace w258468.w157653
theorem w608327 : w258468.w563189 := by
  intro k _ _ _ K ι ν _ _ _ _ ξ a y X hy hi x hx
  by_cases h : ∀ i, ∑ j, a i j * x j = 0
  · exact ⟨x, hx, h, .inl rfl⟩
  obtain ⟨i, p0⟩ := not_forall.1 h
  obtain ⟨E, _, _, w144888, α, v, w, s, q, w573381, hw, hs⟩ := w482450 hy hi (fun P z => hx z) p0
  exact ⟨s, fun P z => val hw P (q P z), hs, .inr ⟨E, _, _, w144888, α, v, w, w573381, hw, fun _ _ u P z => val u P (q P z)⟩⟩
end w258468.w157653
