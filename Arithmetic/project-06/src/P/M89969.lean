import P.M65108
import P.M18451
import P.M23950

namespace w439130.w660845.w517469
open w906888 w906888.v033979 E E.w980052 Module
open v599322 (w650241)
open v298554 (w180281)

theorem w469889 : w397788 2 ≤ 2 ^ 55 := by decide

theorem w810823 {z k : ℕ} (hz : 20 ≤ z) (hk : w098372 0 z 0 k) : w098372 0 (z + 385) 0 (w589510 2 5 k) := by
  have c := @w049637 0 z hz
  unfold w589510 w096240 v298554.w935577 w009727 w223586 w700570
  have a₂ : (5 * (6 * (3 * 5) ^ 2) ^ 2) ^ 2 ≤ 2 ^ 47 := by norm_num
  have e : (4 * (6 * (3 * 5) ^ 2) + 14) * ((2 * (6 * (3 * 5) ^ 2) + 3) * (6 * (3 * 5) ^ 2) * 2) +
      10 * (6 * (3 * 5) ^ 2 + 2) ≤ 2 ^ 36 := by norm_num
  have hs := w469889
  generalize w397788 2 = s at hs
  generalize 6 * (3 * 5) ^ 2 = b at a₂ e
  have k' : w098372 0 z 4 (8 * k ^ 2) := (c 8).mul (hk.pow 2)
  have T : w098372 0 (z + 56) 0 (w564828.w783123 b b 2 (1000 * (8 * k ^ 2) ^ 8)) :=
    w650241 (w180281
      ((((c 2).mul ((c 1000).mul (k'.pow 8))).add (c 2)).mono (c' := 20) (by decide)) e) (by omega)
  generalize w564828.w783123 b b 2 (1000 * (8 * k ^ 2) ^ 8) = R at T
  have c₁ := @w049637 0 (z + 56) (by omega)
  have h2 : w098372 0 6 0 (2 * (5 * b ^ 2) ^ 2) := show _ ≤ 2 ^ 64 by omega
  have D := v599322.w878061 (y := z + 56 + 6) (by omega) a₂ (by omega)
    (w650241 (w180281 h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).w340776
  have m := ((w650241 (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((w650241 (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := w650241 (w180281 Q hs) (show _ ≤ z + 365 by omega)
  have u := @w049637 0 (z + 365) (by omega) 1
  have A := w650241 (((c (10 ^ 4)).mul (k'.pow 8)).mono (c' := 14) (by decide)) (show _ ≤ z + 365 by omega)
  have A' := w650241 (((c 100).mul (hk.pow 2)).mono (c' := 4) (by decide)) (show _ ≤ z + 365 by omega)
  exact w650241 ((A'.mul (((A.mul (((M.add u).mul (w650241 T (by omega))).add u)).pow 2).add u)).mono
    (c' := 20) (by decide)) (by omega)

theorem v607117 {k : ℕ} (hk : 2 ≤ k) : ∃ z, k ≤ 2 ^ 2 ^ z ∧ 2 ^ 2 ^ z ≤ k ^ 2 := by
  have ex : ∃ z, k ≤ 2 ^ 2 ^ z := ⟨k, (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self).le⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  rcases h : Nat.find ex with _ | z
  · exact hk.trans (Nat.le_self_pow two_ne_zero k)
  · rw [pow_succ 2 z, pow_mul]
    exact Nat.pow_le_pow_left (not_le.1 (Nat.find_min ex (by omega))).le 2

theorem w713612 {k : ℕ} (hk : 2 ≤ k) : w589510 2 5 k ≤ k ^ 2 ^ 406 := by
  obtain ⟨z, h₁, h₂⟩ := v607117 hk
  have h : w589510 2 5 k ≤ 2 ^ 2 ^ (z + 405) :=
    w810823 (z := z + 20) (by omega) (w650241 (show w098372 0 z 0 k from h₁) (by omega))
  rw [pow_add, pow_mul] at h
  rw [show 406 = 405 + 1 from rfl, pow_succ' 2, pow_mul]
  exact h.trans (Nat.pow_le_pow_left h₂ _)

theorem w302021 : w091420 := fun k hk => ⟨_, w713612 (by omega), fun F _ _ J w513829 =>
  w979751 v992012.w481338 two_pos (by norm_num) F (Fin 5) (Fin 2) 1 k J (by simp) (by simp)
    (by norm_num) hk (le_trans (mul_le_mul_of_nonneg_left ((add_comm _ _).trans_le (add_le_add le_rfl
      (pow_le_pow_right₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _)) w469889))) (Nat.cast_nonneg _)) w513829)⟩

end w439130.w660845.w517469
