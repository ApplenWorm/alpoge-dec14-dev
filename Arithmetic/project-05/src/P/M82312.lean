module
public import P.M66073

@[expose] public section

namespace w439130.v648205.w308999

theorem w522608 : w485810 := by
  intro h M _ _ _ O K₀ D hq hD z hz
  obtain ⟨Ξ, w943557, hb⟩ := h M O hq K₀ z hz
  exact (O.valuation_le_one_iff _).1
    (hb False D fun g hg => ⟨(O.valuation_le_one_iff _).2 (hD g (w943557 g hg)), False.elim⟩).1

end w439130.v648205.w308999
