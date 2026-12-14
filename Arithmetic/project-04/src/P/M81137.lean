import P.M53535

namespace w439130.w705092.Cone
open w351061 NumberField w439130.V w439130.V.w618655 w374723 w439130.w056610.w637777

theorem w914253 : w175547 := by
  intro G sum s n r X x h₀ hx top hτ w887369 E _ _ z hz
  choose T hT using hτ
  have hT' : x ∘ T = X.τ := funext hT
  obtain ⟨hP, hD⟩ := w523590.w593344 h₀ hx top hT' w887369
  have h := sum s (X.v399641 x h₀ hx top) T hP hD E ⟨z.A, z.φ⟩ fun f hf => hz f (by simpa only [hT', w300917] using hf)
  simp only [w523590.w281520, hT', v812545, w684574, w279887, v994837, w822256, w300917] at h
  exact h.imp id fun h ℓ hℓ hw => h ℓ hℓ fun w => (hw w).imp fun _ hu => ⟨hu.1.1, hu.1.2, hu.2⟩

end w439130.w705092.Cone
