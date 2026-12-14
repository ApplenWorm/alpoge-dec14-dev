import P.M18374
import P.M91614

namespace w439130.v240138
open w561874

theorem v884379 (h : w584245) : v251379 := by
  intro K L _ _ _ _ _ _ W hW f hf
  have hb := (h.basic K L W hW).2.2.1
  have g : w778918 W f := fun V hV => ⟨(hb V).2.1, ((hb V).2.2.2 f hV).2⟩
  have ne := w659288 h.w952221 W hf
  have := w563048.V.w275895 hf
  obtain ⟨R, hR⟩ := w776436 hf g ne
  have g' : v878938 W f R := ⟨ne.imp fun V hV => ⟨hV, (hR _).2 ⟨V, hV, rfl⟩⟩, fun x => (w698617 hR).2⟩
  refine ⟨w114534 hR, ne, w865689 h hW f, w368277 f, w783041 h hW hf g', w203091 h hW hf g', w712042 h hW hf g',
    fun V hV x hx => ?_, w559971 hR⟩
  obtain ⟨s, h1, h2, h3⟩ := w469572 hR hV hx
  exact w803765 g (w712042 h hW hf g') hV h1 h2 h3

end w439130.v240138
