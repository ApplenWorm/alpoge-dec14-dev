module
public import P.M33885

@[expose] public section

namespace w439130.w611278

theorem w052142 : w809375 := by
  intro w775088 hdesc g
  obtain ⟨M₀, w140021, h⟩ := w775088 g
  refine ⟨M₀, w140021, fun M hM hdvd τ hτ I b hb hW => ?_⟩
  obtain ⟨A, B, d, e, hA, hB, w759487, z, w670538, w937041⟩ := h M hM hdvd τ hτ I b hb hW
  obtain ⟨A', B', w882300, w553085, hA', hB', w303391, w603388⟩ :=
    hdesc g M hM τ hτ I b A B d e hA hB w759487 z w670538 w937041
  exact ⟨A', B', d, e, w882300, w553085, hA', hB', w303391, z, w603388, w937041⟩

end w439130.w611278
