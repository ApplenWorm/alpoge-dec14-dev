import P.M56867
import P.M69451

namespace w439130.v262029.w374723.w410618
open w439130.V.w618655 w439130.V.w214750

theorem w291481 : w955880 := by
  intro A hA G hG w864562 G' hG'
  have loc : v349236 G := hA.2.2.1 G hG
  have level := w374404.w233444.level G (w126701 G) ⟨w864562, fun _ => le_rfl⟩ loc.2.2.1 loc.2.2.2.1
  exact w374404.w233444.adjoin G (w126701 G) G' ⟨w864562.w126701, hG'⟩ level

end w439130.v262029.w374723.w410618
