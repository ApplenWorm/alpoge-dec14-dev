import P.M86570
import P.M60607
import P.M05515
import P.M16940

namespace w595962.v240081

open w595962.v556251

theorem v818318 : w991617 := fun e C => ⟨w991617.w831606, fun G hG he hC g d => by
  have : v295377 (w126701 G) C := ⟨fun n d => (hC n d).trans (hG.w464388 _)⟩
  have : w175802 (w126701 G) e := @v295377.bound _ e ⟨he⟩ hG
  have key := w991617.w676060 (E := e) (C := C) hG.w126701 g d
  rw [Function.iterate_succ_apply']
  exact key.trans (hG.w126701.w126701.w464388 _)⟩

end w595962.v240081
