import Mathlib
set_option autoImplicit false
namespace w249175.P.w282520

theorem w170375 {M N : Type} [AddCommGroup M] [AddCommGroup N] (H : Set M) (F : M → N) (ne : H.Nonempty)
    (sub : ∀ a ∈ H, ∀ b ∈ H, a - b ∈ H ∧ F (a - b) = F a - F b) :
    (0 ∈ H ∧ F 0 = 0) ∧ (∀ a ∈ H, -a ∈ H ∧ F (-a) = -F a) ∧ (∀ a ∈ H, ∀ b ∈ H, a + b ∈ H ∧ F (a + b) = F a + F b) ∧
      ∀ a ∈ H, ∀ n : ℕ, n • a ∈ H ∧ F (n • a) = n • F a := by
  obtain ⟨o, ho⟩ := ne
  have z : 0 ∈ H ∧ F 0 = 0 := by simpa using sub o ho o ho
  have w571971 : ∀ a ∈ H, -a ∈ H ∧ F (-a) = -F a := fun a ha => by simpa [z.2] using sub 0 z.1 a ha
  have ad : ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H ∧ F (a + b) = F a + F b := fun a ha b hb => by
    simpa [(w571971 b hb).2] using sub a ha (-b) (w571971 b hb).1
  refine ⟨z, w571971, ad, fun a ha n => ?_⟩
  induction n with
  | zero => simpa using z
  | succ n ih => rw [succ_nsmul, succ_nsmul, ← ih.2]; exact ad _ ih.1 a ha

theorem v964276 {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module ℚ M] [Module ℚ N] (ψ : M →ₗ[ℚ] N) {n l : ℕ}
    (n0 : n ≠ 0) (w702372 : l ≠ 0) (v : M) : ∃ w, (n • l • ψ) w = ψ v := by
  refine ⟨((n * l : ℕ) : ℚ)⁻¹ • v, ?_⟩
  rw [smul_smul, LinearMap.smul_apply, map_smul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (mul_ne_zero n0 w702372)), one_smul]

theorem v952775 (B d w k a b c e : ℕ) (hd : 0 < d) (hk : k ≤ w * d) (w085426 : a ≤ b) (hb : 1 ≤ b) (he : 9 * (1 + w) * (b + c) ≤ e) :
    (B + 2 * (w * d)) ^ a * (16 * (2 * k) ^ c + 1) ≤ (B + 2 * d) ^ e := by
  have h2 : 2 ≤ B + 2 * d := by omega
  have h3 : B + 2 * (w * d) ≤ (B + 2 * d) ^ (1 + w) := by
    have p1 : w + 1 ≤ (B + 2 * d) ^ w := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left h2 w)
    rw [pow_add, pow_one]
    exact le_trans (by nlinarith [Nat.zero_le (B * w)]) (Nat.mul_le_mul_left _ p1)
  generalize B + 2 * d = X at h2 h3
  have h4 : (2 * k) ^ c ≤ X ^ ((1 + w) * c) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (le_trans (by omega) h3) c
  have h5 : 1 ≤ X ^ ((1 + w) * c) := Nat.one_le_pow _ _ (by omega)
  have w911673 : 16 * (2 * k) ^ c + 1 ≤ X ^ 5 * X ^ ((1 + w) * c) :=
    le_trans (by omega) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 5))
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left h3 a) w911673).trans ?_
  rw [← pow_mul, ← pow_add, ← pow_add]
  refine Nat.pow_le_pow_right (by omega) (le_trans ?_ he)
  nlinarith [Nat.mul_le_mul_left w w085426, Nat.zero_le (w * b), Nat.zero_le (w * c)]

theorem w621021 (B d w k a b c e : ℕ) (hd : 0 < d) (hk : k ≤ w * d) (w085426 : a ≤ b) (hb : 1 ≤ b) (he : 9 * (1 + w) * (b + c) ≤ e)
    (t : ℝ) (h : 1 ≤ ((B : ℝ) + 2 * (w * d : ℕ)) ^ a * ((16 * ((2 * k) ^ c : ℕ) + 1) * max t 0)) :
    ((B : ℝ) + 2 * (w * d : ℕ)) ^ a * ((16 * ((2 * k) ^ c : ℕ) + 1) * max t 0) ≤ ((B + 2 * d) ^ e : ℕ) * t := by
  rcases le_total t 0 with t0 | t0
  · rw [max_eq_right t0, mul_zero, mul_zero] at h
    exact absurd h (by norm_num)
  rw [max_eq_left t0, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast v952775 B d w k a b c e hd hk w085426 hb he) t0

end w249175.P.w282520
