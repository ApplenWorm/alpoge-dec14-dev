import P.M81994
import P.M34439
import P.M08219

set_option autoImplicit false
namespace w175273.v074069.w886607
open Matrix Complex

theorem w759413 : w448370 := fun _ _ => w241018
theorem w814753 : w435170 := fun g M => by
  obtain ⟨C, c0, h⟩ := w228282.w468798.w799655.w288463 g
  refine ⟨C ^ g, g, fun τ t => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_⟩
  have := h τ (1 + ∑ i, ∑ j, |w810138.w040329 τ i j|) (fun i => (((c i : ℕ) : ℚ) / M : ℚ)) (le_add_of_nonneg_right (by positivity))
    (w098123 t.2 (by positivity) (by
      rw [Fintype.sum_sum_type]
      refine le_add_of_nonneg_of_le zero_le_one (le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_sum fun i _ => ?_))
      rw [Fintype.sum_sum_type]
      exact le_add_of_le_of_nonneg le_rfl (by positivity)))
  rw [← mul_pow]
  simpa only [w228282.w309952, w810138.w814753, w810138.w456816, ofReal_ratCast] using this

end w175273.v074069.w886607
