import P.M36061
import P.M58693
import P.M06135
set_option autoImplicit false
noncomputable section
namespace w228282.w580425
open w810138
theorem w228190 : w299075 := fun g R₀ hR hg => by
  have := N.w546157 g
  refine ⟨1 / N.v040221 g, ?_, by positivity, fun τ h => (N.w638563 τ h).imp fun _ => N.w328104⟩
  rw [one_div, inv_inv]
  exact_mod_cast (Nat.le_mul_of_pos_left _ (by norm_num)).trans (w299695.G.w517979 hR hg)
end w228282.w580425
