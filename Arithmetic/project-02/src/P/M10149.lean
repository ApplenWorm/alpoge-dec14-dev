import P.M78473
noncomputable section
namespace w439130.w893729.w052580.w429407
open CategoryTheory AlgebraicGeometry w285463

def w388257 : Prop := w357613 fun {E A} _ _ _ _ C _ {𝒳} f i =>
  ∀ y, (f y).asIdeal = ⊥ → (f.stalkMap y).hom.FormallySmooth

theorem reduce (w537204 : w566097) (hint : Integral) (hgen : w388257) : w623673 := by
  intro E A _ _ _ _ _ _ C _ _ 𝒳 f i hm U δ hc y hy
  obtain ⟨hI, e, -, he, -, -, -⟩ := hint E A C 𝒳 f i hm
  have key := w667821 w537204 C f e he U δ hc y hy
  exact ⟨key, fun h0 => key.mp (hgen E A C 𝒳 f i hm y h0)⟩

end w439130.w893729.w052580.w429407
