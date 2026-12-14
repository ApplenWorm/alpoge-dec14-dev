module
public import P.M07829
public import P.M68805

@[expose] public section

namespace w439130.w165611

open NumberField Module

theorem w368539 : v286976 := by
  intro d J
  obtain ⟨k, hk⟩ := w439130.V.v992012.w607606 d J
  refine ⟨k, fun F _ _ hF => ?_⟩
  obtain ⟨hfin, hcard⟩ := hk F hF
  rw [← hfin.cast_ncard_eq]
  exact_mod_cast hcard

end w439130.w165611
