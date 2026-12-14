import P.M32657
import P.M58644
set_option autoImplicit false

namespace w803620.w719281

theorem w410916 (w102785 : w803620.w866873) : w803620.w872263 := by
  intro k Ω R _ _ _ _ _ _ _ _ fg τ κ _ _ _ _ t u O i tt w269440
  have := (w102785 k R fg (τ ⊕ κ) O u i w269440).1.1
  refine or_iff_not_imp_left.2 fun n => ?_
  obtain ⟨s, hs⟩ := not_forall.1 n
  exact w791147 O tt w269440.1 w269440.2.1 w269440.2.2 s hs _ rfl

end w803620.w719281
