import Mathlib

open Filter in
theorem w341306.w810565.v655071 (c p E : ℕ) {τ : ℝ} (t : τ ∈ Set.Ioc (0 : ℝ) 1) : ∀ᶠ m : ℕ in atTop, ∃ j i, 1 * m = j + 1 ∧ ⌈m * (1 + τ)⌉₊ + E = j + i ∧
    ∀ r : ℕ, r ≤ c * i * (j + i + 1) ^ p → r < (((2 * 3 ^ p * c + 1 : ℕ) : NNReal) : ℝ) * τ * m ^ (p + 1) := by
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const t.1).eventually_ge_atTop (E + 2), eventually_gt_atTop 0] with m l m0
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero m0.ne'
  have t0 := t.1
  have u : (0 : ℝ) < (j + 1 : ℕ) := Nat.cast_pos.2 m0
  obtain ⟨i, e⟩ := Nat.exists_eq_add_of_le (show j ≤ ⌈(j + 1 : ℕ) * (1 + τ)⌉₊ + E from le_add_right (j.le_succ.trans
    (Nat.cast_le.1 ((le_mul_of_one_le_right u.le (by linarith)).trans (Nat.le_ceil _)))))
  refine ⟨j, i, one_mul _, e, fun r h => ?_⟩
  have a := Nat.ceil_lt_add_one (show 0 ≤ (j + 1 : ℕ) * (1 + τ) by positivity)
  have b := congrArg (Nat.cast : ℕ → ℝ) e
  have d := mul_le_of_le_one_right u.le t.2
  have h' := (Nat.cast_le (α := ℝ)).2 h
  push_cast at a b d h' l u ⊢
  calc _ ≤ c * (2 * ((j + 1) * τ)) * (3 * (j + 1)) ^ p := h'.trans (by gcongr <;> linarith)
    _ = 2 * 3 ^ p * c * τ * (j + 1) ^ (p + 1) := by rw [mul_pow]; ring
    _ < _ := by gcongr; exact lt_add_one _
