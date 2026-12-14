module
public import P.M38771

@[expose] public section

namespace w439130.w611278

theorem w640608 : w470848 := by
  intro w838066 g
  refine ⟨2, two_pos, fun M hM w210011 τ hτ w884265 => ?_⟩
  obtain ⟨c', -, hc'⟩ :=
    w838066 g 2 M τ (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) le_rfl hM w210011 hτ
  exact hc' (congrFun w884265 c')

end w439130.w611278
