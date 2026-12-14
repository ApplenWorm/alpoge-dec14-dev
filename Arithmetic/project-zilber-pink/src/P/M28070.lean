import P.M68241
import P.M64142
import P.M12715

set_option autoImplicit false
noncomputable section
namespace w581521.Z.w384949
open w581521.w964983 (v376252)

theorem v490912 (cn : w964983.w731612) (w130284 : v783488.w832119) : w795207 := fun D => by
  obtain ⟨c, u, w592866, h⟩ := (w964983.P.v952775 (M := 3) ⟨cn, L.w172982, L.w337615, L.w764984, w130284, L.w229411⟩ (w964983.P.w350410 (D := D))).sum
  obtain ⟨C, c', hC, -⟩ := (cn D).2.2.2.2
  refine ⟨c, fun γ => (1 + C) ^ c * u γ, w592866.mul_left _, fun y hy γ => ?_⟩
  obtain ⟨a, b, d, -, e⟩ := hC _ (v783488.w851393.w893910 (v783488.w851393.w206181 γ.2) hy)
  have C0 : 0 ≤ 1 + C := add_nonneg zero_le_one ((norm_nonneg _).trans e)
  have k : v376252 D (v089970 γ.1 y) ≤ (1 + ‖y‖) * ((1 + C) * ((1 + ‖y‖) * (1 + ‖v089970 γ.1 y‖))⁻¹) := by
    rw [mul_left_comm, mul_inv, mul_inv_cancel_left₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  refine (pow_le_pow_left₀ a.le k c).trans ?_
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h γ y hy) (pow_nonneg C0 _)) (by positivity)

end w581521.Z.w384949
