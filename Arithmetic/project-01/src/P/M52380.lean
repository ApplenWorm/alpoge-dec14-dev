import P.M19154

set_option autoImplicit false
namespace w803620.w190629
theorem v798554 {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K} {O : ValuationSubring K} {m n : ℕ} {g π : K}
    {γ : O.ValueGroup} (h : π ≠ 0) : w588642 D O m (g * π ^ n) γ ↔ w588642 D O m g (γ * O.valuation π⁻¹ ^ n) := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have := a.smul (g' := π⁻¹ ^ n) le_rfl
    rwa [mul_left_comm, ← mul_pow, inv_mul_cancel₀ h, one_pow, mul_one, map_pow, mul_comm] at this
  · have := a.smul (g' := π ^ n) le_rfl
    rwa [mul_comm _ g, mul_left_comm, map_pow, ← mul_pow, ← map_mul, mul_inv_cancel₀ h, map_one, one_pow, mul_one] at this
theorem flat (m μ n : ℕ) (h : m + 2 - (m + 2) ⌈/⌉ μ = 0) : n - n ⌈/⌉ μ = 0 := by
  rcases μ with _ | _ | μ
  · simp at h
  · simp
  · have : (m + 2) ⌈/⌉ (μ + 1 + 1) < m + 2 := by
      rw [Nat.ceilDiv_eq_add_pred_div, Nat.div_lt_iff_lt_mul (by omega), show m + 2 + (μ + 1 + 1) - 1 = m + μ + 3 by omega]
      nlinarith [Nat.zero_le (m * μ)]
    omega
theorem w938749 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {h u : Γ} {c e q m f : ℕ} (h1 : 1 ≤ h) (u1 : 1 < u) (nm : c * (m + 1) + q < e * (m + 2)) (z : ¬ (h = 1 ∧ f = 0)) :
    (h ^ c * u ^ f) ^ (m + 1) * h ^ q < (h ^ e * u ^ f) ^ (m + 2) := by
  rw [mul_pow, mul_pow, mul_right_comm, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
  have p := pow_pos (zero_lt_one.trans_le h1)
  have p' := pow_pos (zero_lt_one.trans u1)
  rcases h1.eq_or_lt with rfl | l
  · rw [one_pow, one_pow, one_mul, one_mul]
    exact pow_lt_pow_right₀ u1 (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pos_of_ne_zero fun q => z ⟨rfl, q⟩))
  · exact (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ l nm) (p' _)).trans_le (mul_le_mul' le_rfl (pow_le_pow_right₀ u1.le (Nat.mul_le_mul_left f (by omega))))
end w803620.w190629
