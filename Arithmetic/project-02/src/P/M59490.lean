import P.M90145
import P.M26741
import P.M75159

namespace w439130.Flat.v033979
open E.w980052 w439130.w906888.v033979
open v599322 (w650241)

def w192304 : ℕ → ℕ := w185777 fun a => w965443 (w315540 2 (5 * a ^ 2))

theorem w240689 (t : ℕ) : w192304 t ≤ 2 ^ (4096 * (t + 1)) ^ 864 := by
  obtain ⟨y, hy⟩ : ∃ y, y = Nat.log 2 (t + 1) := ⟨_, rfl⟩
  have t₁ : t + 1 ≤ 2 ^ (y + 1) := hy ▸ (Nat.lt_pow_succ_log_self one_lt_two _).le
  have t₂ : 2 ^ y ≤ t + 1 := hy ▸ Nat.pow_log_le_self 2 t.succ_ne_zero
  have hr : w484530 t + 1 ≤ 2 ^ (y + 6) := by
    rw [w484530, pow_add] at *
    omega
  have ha : w696125 (w484530 t) ≤ 2 ^ (24 * y + 264) :=
    calc _ ≤ (2 ^ 20 * (w484530 t + 1) ^ 4) ^ 6 := Nat.pow_le_pow_left (by
            have : 0 < (w484530 t + 1) ^ 3 := by positivity
            rw [v440608, w807820, pow_succ _ 3]
            nlinarith [Nat.zero_le (w484530 t * (w484530 t + 1) ^ 3)]) 6
      _ ≤ (2 ^ 20 * (2 ^ (y + 6)) ^ 4) ^ 6 := by gcongr
      _ = _ := by rw [← pow_mul, ← pow_add, ← pow_mul, show (20 + (y + 6) * 4) * 6 = 24 * y + 264 by ring]
  unfold w192304 w185777 w965443
  generalize w696125 (w484530 t) = a at ha
  generalize hx : 24 * y + 264 = x at ha
  have c := @w049637 0 (2 * x + 100) (by omega)
  have up : ∀ {v i : ℕ}, v ≤ 2 ^ i → i ≤ 2 * x + 100 → w098372 0 (2 * x + 100) 0 v := fun h hi =>
    w397003 (h.trans (Nat.pow_le_pow_right two_pos hi))
  have hk : w098372 0 (2 * x + 100) 16 (w485973 a) := ((c 1000).mul ((up ha (by omega)).pow 4)).mono (by decide)
  have hb : 5 * a ^ 2 ≤ 2 ^ (2 * x + 6) := by
    rw [pow_add, mul_comm, mul_comm 2 x, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left ha 2) (by norm_num)
  have F := w809170 (by omega) two_pos (Nat.le_self_pow (by omega) 2) hb hk
  have c' := @w049637 0 (36 * x + 430) (by omega)
  have m := w650241 (up ((Nat.le_succ _).trans hr) (by omega)) (show _ ≤ 36 * x + 430 by omega)
  refine le_trans (w098372.mono (c' := 20) ((((((c' 100).mul (w650241 hk (by omega))).mul (F.add (c' 1))).pow 2).add
    ((c' 40).mul (m.pow 2)))) (by decide)) (Nat.pow_le_pow_right two_pos ?_)
  calc 2 ^ (36 * x + 430 + 20) ≤ 2 ^ ((12 + y) * 864) := Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ _ := by
      rw [pow_mul, pow_add]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ t₂) _

theorem w085681 (h : w780692 w192304 (w397788 2)) : w377971 := fun t F _ _ x h₀ h₁ =>
  have one : 1 ≤ 1 + Real.log (Module.finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  (h t F x h₀ h₁).trans (add_le_add le_rfl (mul_le_mul (Nat.cast_le.2 (w240689 t))
    (pow_le_pow_right₀ one (by decide)) (by positivity) (Nat.cast_nonneg _)))

end w439130.Flat.v033979
