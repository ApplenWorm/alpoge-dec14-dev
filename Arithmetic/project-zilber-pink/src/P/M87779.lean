import P.M94321
import P.M86607
import P.M37438
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w678882
open MvPowerSeries Matrix
variable {p : ℕ} {e : Loc p} (r : w682062 e) {d j : ℕ} {y : r.O}
theorem w021916 (wt : w460388) : w805504 := fun _ => ⟨1, one_pos, fun p e _ _ r => ⟨fun y ⟨P, P0, h⟩ => by
  have le : r.ι.range ≤ w617383 r := fun _ ⟨s, q⟩ => ⟨0, 0, by rw [pow_zero, one_mul, ← q]; exact w595539 r 0 s⟩
  exact v784864 r wt _ (P.map (Subring.inclusion le)) (Nat.lt_succ_self _) ((Polynomial.map_ne_zero_iff (Subring.inclusion_injective le)).2 P0)
    ((Polynomial.eval₂_map _ _ y).trans h), fun s j y n ⟨s₀, q⟩ d l => by
  obtain ⟨i, l', v, s', u, rfl⟩ := v752736 (w413722 wt) j s n
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le l'
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨w, k⟩ := v482476 r u (mul_mem (w546603 r (i + a + b) (a + b)) (w595539 r _ s'))
  have t : w⁻¹.1.1 * w.1.1 = 1 := congrArg Subtype.val w.inv_mul
  rw [map_natCast, map_add, map_mul, map_mul, map_pow, map_natCast, ← r.w857491.2.2, ← up r (i + a + b)] at q
  exact (show r.τ.1 ^ a * w⁻¹.1.1 * r.ι s₀ = r.τ.1 ^ (i + a) * y by
    linear_combination r.τ.1 ^ a * w⁻¹.1.1 * q + r.τ.1 ^ (i + a) * y * t - r.τ.1 ^ (i + a) * y * w⁻¹.1.1 * k) ▸
      mul_mem (mul_mem (w546603 r _ a) w⁻¹.1.2) (w595539 r _ _)⟩⟩
end w581521.w380013.w678882
