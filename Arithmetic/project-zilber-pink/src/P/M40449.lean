import P.M93253
import P.M89826
import P.M38284
set_option autoImplicit false
namespace w581521.w243304.w339835
open w581521.w397618 w581521.w397618.w534253 w581521.v169275

theorem w204239 : w064820 := fun T m V _ _ A A' l ⟨le, e⟩ a b => by
  have l' : m.v080436 A' := ⟨l.1, l.2.1, l.2.2⟩
  refine ⟨m.w152723 b, fun c hc s hs => w357064 _ (fun f h => m.w708764.2 ((m.w708764.1 h).imp_left fun u g v => u g (a v))) le
    (fun x h hx => m.w708764.2 ⟨fun g u => hx (T.ρ g).toRingEquiv (fun y k => ⟨l'.w006465 V (b u) k, ?_⟩) fun y k => (m.w708764.1 k).1 g u,
      (m.w708764.1 h).2⟩) s (e c hc s hs)⟩
  rw [show (T.ρ g).toRingEquiv.symm y = T.ρ g⁻¹ y from (RingEquiv.symm_apply_eq _).2 (v074746 g y).symm]
  exact l'.w006465 V (inv_mem (b u)) k

end w581521.w243304.w339835
