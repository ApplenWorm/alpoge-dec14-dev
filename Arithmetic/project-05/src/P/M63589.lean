module
public import P.M29757

public section

namespace w387988

open w351061

theorem w614507 : w230425 := by
  intro w062432
  refine ⟨fun H ε hε => ?_, fun H ε hε => ?_⟩
  · obtain ⟨K, hK⟩ := H ε hε
    refine ⟨K, fun a b c ha hb hc hab => ?_⟩
    rw [← w062432]
    exact hK a b c ha hb hab hc
  · obtain ⟨K, hK⟩ := H ε hε
    refine ⟨K, fun a b c ha hb hab hc => ?_⟩
    rw [w062432]
    exact hK a b c ha hb hc hab

end w387988
