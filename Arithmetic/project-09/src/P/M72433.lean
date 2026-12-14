module
public import P.M34928
public import P.M35996
public import P.M19627

@[expose] public section

namespace w439130.v262029.w374723.w410618
open w439130.V.w618655

namespace w718769

private theorem w463303 {G G' : ℕ → ℕ} (hG : w767388 G) (hG' : ∀ b, (w126701^[8] G) b ≤ G' b) :
    Lift (w126701^[3] G) G' := by
  refine ⟨hG.w812168 3, fun b => ?_⟩
  have h4 : w126701^[4] G = w126701 (w126701^[3] G) := Function.iterate_succ_apply' w126701 3 G
  calc (w126701^[3] G)^[99] b = (w126701^[3] G)^[99 ^ 1] b := by rw [pow_one]
    _ ≤ w126701 (w126701^[3] G) b := (hG.w812168 3).w111181 (by   norm_num) b
    _ = w126701^[4] G b := by rw [h4]
    _ ≤ w126701^[4 + 4] G b := hG.w375972 4 4 b
    _ ≤ G' b := hG' b

end w718769

theorem w638476 : ∀ (w910333 : w713627), w718769 := by
  intro size G hG hC G' hG'
  exact w798481.w174525 (w126701^[3] G) G' (w718769.w463303 hG hG')
    (size G hG hC (w126701^[3] G) fun _ => le_rfl)

end w439130.v262029.w374723.w410618
