module
public import P.M29757

@[expose] public section

namespace w387988

private lemma w805174 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hmn : ¬(m = 2 ∧ n = 2)) : (1 : ℝ) / m + 1 / n ≤ 5 / 6 := by
  have key : ∀ a b : ℕ, 3 ≤ a → 2 ≤ b → (1 : ℝ) / a + 1 / b ≤ 5 / 6 := fun a b ha hb => by
    have h₁ := one_div_le_one_div_of_le (by norm_num) (show (3 : ℝ) ≤ a by exact_mod_cast ha)
    have h₂ := one_div_le_one_div_of_le (by norm_num) (show (2 : ℝ) ≤ b by exact_mod_cast hb)
    linarith
  rcases Nat.lt_or_ge 2 m with h | h
  · exact key m n h hn
  · rw [add_comm]
    exact key n m (by omega) hm

private lemma w443896 {x y : ℕ} {c δ : ℝ} (hc₁ : c ≤ 1) (hδ : 0 < δ)
    (h : x ^ 2 < y ^ 2) :
    c * ((y ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 6 - δ) ≤ ((y ^ 2 : ℕ) : ℝ) - (x ^ 2 : ℕ) := by
  have hxy : x < y := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le y) h
  have hy : (1 : ℝ) ≤ ((y ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have w432456 : ((y ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) = y := by
    rw [← Real.sqrt_eq_rpow]
    push_cast
    exact Real.sqrt_sq (Nat.cast_nonneg y)
  have hxy' : (x : ℝ) + 1 ≤ y := by exact_mod_cast hxy
  calc c * ((y ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 6 - δ) ≤ 1 * ((y ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
        gcongr
        linarith
    _ = y := by rw [one_mul, w432456]
    _ ≤ ((y ^ 2 : ℕ) : ℝ) - (x ^ 2 : ℕ) := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) x]

theorem w526234 : w649360 := by
  intro hB δ hδ
  obtain ⟨K, hK⟩ := hB δ hδ
  have hK₁ : (1 : ℝ) ≤ max K 1 := le_max_right _ _
  have hc₀ : 0 < max K 1 ^ (-(1 + δ)⁻¹) := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨max K 1 ^ (-(1 + δ)⁻¹), hc₀, ?_⟩
  rintro u v hu huv ⟨x, m, hm, rfl⟩ ⟨y, n, hn, rfl⟩
  by_cases hmn : m = 2 ∧ n = 2
  · obtain ⟨rfl, rfl⟩ := hmn
    exact w443896 (Real.rpow_le_one_of_one_le_of_nonpos hK₁ (by
      have : 0 < (1 + δ)⁻¹ := by positivity
      linarith)) hδ huv
  have hx : x ≠ 0 := by rintro rfl; simp [zero_pow (by omega : m ≠ 0)] at hu
  have hy : y ≠ 0 := by rintro rfl; simp [zero_pow (by omega : n ≠ 0)] at huv
  have hs := w805174 hn hm (fun h => hmn ⟨h.2, h.1⟩)
  have hk : (1 : ℤ) * (y : ℤ) ^ n - 1 * (x : ℤ) ^ m ≠ 0 := by
    have : (x : ℤ) ^ m < (y : ℤ) ^ n := by exact_mod_cast huv
    linarith
  have key := hK 1 1 y x n m one_ne_zero one_ne_zero (by exact_mod_cast hy) (by exact_mod_cast hx)
    (by omega) (by omega) hk
  push_cast at key
  simp only [w325333, w351061.w856042, Int.natAbs_one, Nat.primeFactors_one, Finset.prod_empty,
    Nat.cast_one, one_mul, abs_pow, Nat.abs_cast, one_div] at key
  have hxy : (x : ℝ) ^ m < (y : ℝ) ^ n := by exact_mod_cast huv
  rw [max_eq_left hxy.le, abs_of_pos (sub_pos.2 hxy)] at key
  have w573381 : 1 ≤ (y : ℝ) ^ n := by exact_mod_cast Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hy)
  have hδ₁ : 0 < 1 + δ := by linarith
  push_cast
  rw [← Real.rpow_le_rpow_iff (by positivity) (sub_pos.2 hxy).le hδ₁,
    Real.mul_rpow hc₀.le (by positivity), ← Real.rpow_mul (by linarith),
    ← Real.rpow_mul (by linarith), neg_mul, inv_mul_cancel₀ hδ₁.ne', Real.rpow_neg_one,
    inv_mul_le_iff₀ (by linarith)]
  simp only [one_div] at hs
  calc ((y : ℝ) ^ n) ^ ((1 / 6 - δ) * (1 + δ))
      ≤ ((y : ℝ) ^ n) ^ (1 - (1 + δ) * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹)) :=
        Real.rpow_le_rpow_of_exponent_le w573381
          (by nlinarith [mul_le_mul_of_nonneg_left hs hδ₁.le, sq_nonneg δ])
    _ ≤ K * ((y : ℝ) ^ n - (x : ℝ) ^ m) ^ (1 + δ) := key
    _ ≤ max K 1 * ((y : ℝ) ^ n - (x : ℝ) ^ m) ^ (1 + δ) := by gcongr; exact le_max_left _ _

end w387988
