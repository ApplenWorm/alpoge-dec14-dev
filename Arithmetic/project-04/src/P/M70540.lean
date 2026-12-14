import P.M32657
import P.M58644
set_option autoImplicit false

namespace w803620.w719281
open IntermediateField Set

theorem w107538 (eta : w803620.w584885) (w420516 : w803620.w494866) : w803620.w951829 := by
  intro k K _ _ _ _ fg σ _ _ O u i δ w269440 un w374330
  obtain ⟨θ, χ, top, w368920⟩ := (w420516 k K fg σ O u i w269440).2 un
  have : CharZero (adjoin k (range u)) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have e := eta (adjoin k (range u)) K O θ χ δ w368920 (by
    rintro _ ⟨a, rfl⟩ o
    exact v959090 w269440.2.1 w269440.2.2 un.1 δ (fun c => w374330 _ (Or.inl ⟨c, rfl⟩) (w758479 w269440.2.2 c))
      (fun j => w374330 _ (Or.inr ⟨j, rfl⟩) (w097851 w269440.2.1 w269440.2.2 j)) _ a.2 o)
  rw [top] at e
  exact fun a _ o => e a IntermediateField.mem_top o

end w803620.w719281
