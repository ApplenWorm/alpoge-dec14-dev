import P.M58304
set_option autoImplicit false
namespace w299695
variable {j R g : ℕ}
theorem w090616.v458496 {x : ℝ} (h : |x| ≤ 65536) : w090616 j R x := w090616.v952775 h
theorem Le.w525027 (h : Le j R g) : Le (j + 2) R (Fintype.card (w810138.w613553 g × w810138.w613553 g)) := by
  simpa using (h.add h).mul (h.add h)
theorem Le.w109297 (h : Le j R g) : Le (j + 3) R (Fintype.card ((w810138.w613553 g × w810138.w613553 g) × (w810138.w613553 g × w810138.w613553 g))) := by
  rw [Fintype.card_prod]; exact h.w525027.mul h.w525027
theorem w021302 (C : ℝ) (k : ℕ) : ∃ c : ℕ, c = ⌈C⌉₊ + k ∧ ∀ B : ℝ, 2 ≤ B → C * B ^ k ≤ B ^ c := by
  refine ⟨_, rfl, fun B hB => ?_⟩
  have h : C ≤ 2 ^ ⌈C⌉₊ := (Nat.le_ceil C).trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (h.trans (pow_le_pow_left₀ (by norm_num) hB _)) (by positivity)
end w299695
