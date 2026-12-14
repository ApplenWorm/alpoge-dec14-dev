import P.M87876
import P.M19154
import P.M81094

set_option autoImplicit false
noncomputable section
namespace w259781.w639979

theorem w115587 : w259781.w162231 := by
  intro Ω R _ _ _ _
  refine ⟨fun A q hY h => v600148 A q hY h, fun ι _ y f h => ?_⟩
  obtain ⟨T, hT⟩ := v950772 (Ω := Ω) y f fun hf O hO hlt => by
    have pos : (⊥ : O.ValueGroup) < O.valuation f :=
      lt_of_le_of_lt bot_le (zero_lt_iff.2 ((map_ne_zero O.valuation).2 hf))
    exact absurd (h O hO) (not_le.2 ((Finset.sup_lt_iff pos).2 fun i _ => hlt i))
  exact ⟨T, fun O => hT O _ _ (w803620.w017923 _ O) (fun c m => w803620.w647261 (fun c : T => algebraMap Ω R c) O ⟨c, m⟩)
    (w803620.w975473 O y)⟩

end w259781.w639979
