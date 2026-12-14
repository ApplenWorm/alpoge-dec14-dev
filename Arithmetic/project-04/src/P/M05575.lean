import P.M32657
import P.M48928
set_option autoImplicit false

namespace w803620.w719281

theorem w499190 : w803620.w681056 := by
  intro k K _ _ _ _ ι κ _ _ z x a
  refine w218894 (ht z) (fun O => le_max_left _ _) (fun O s m => ?_) a
  obtain ⟨b, rfl⟩ := m
  exact le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (z i)) (Finset.mem_univ b))

end w803620.w719281
