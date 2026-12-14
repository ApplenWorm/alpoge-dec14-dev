import P.M80563
import P.M30056

set_option autoImplicit false
namespace w803620.w975758

theorem v821038 (sub : w803620.w456900) (rat : w803620.w275580) (w401430 : w803620.w357598) : w803620.w226204 := by
  intro F K _ _ _ _ r ψ B μ δ gt w281695 li top hδ
  obtain ⟨L, _, _, _, _, j, fr⟩ := w401430.2 F K gt.1 (AlgebraicClosure F)
  obtain ⟨d, hd⟩ := w974392 j fr.1 δ
  exact w443571 j fr.1 ((w401430.1 F (AlgebraicClosure F) L K j gt.1 w281695 fr).2.1 _ ψ li) top hδ hd fun ⟨K₀, t, tr, w504903⟩ => w252292 j sub rat gt fr.1 K₀ t tr w504903

end w803620.w975758
