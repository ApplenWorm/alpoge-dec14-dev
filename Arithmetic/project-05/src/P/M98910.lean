module
public import P.M18343

@[expose] public section

namespace w387988

private lemma w373557 {a b : ℕ} (ha : 0 < a) (hab : a < b) {k s : ℕ} (hk : 1 ≤ k)
    (hs : s ^ 4 < k ^ 3)
    (hK : ((1071 / (Real.log b - Real.log a)) ^ 8 : ℝ) < k) :
    (1024 : ℝ) * (a : ℝ) ^ k * (k : ℝ) ^ (2 * s + 4) < (b : ℝ) ^ k := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast ha.trans hab
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w532320 : (0 : ℝ) < k := by linarith
  set c := Real.log b - Real.log a with w215133
  have hc : 0 < c := by
    have : Real.log a < Real.log b := Real.log_lt_log ha' (by exact_mod_cast hab)
    linarith
  set y : ℝ := (k : ℝ) ^ (((8 : ℕ) : ℝ)⁻¹) with w964859
  have w634868 : y ^ 8 = k := Real.rpow_inv_natCast_pow w532320.le (by norm_num)
  have hy1 : 1 ≤ y := Real.one_le_rpow hk' (by positivity)
  have hy0 : 0 < y := by linarith
  have w890963 : Real.log k ≤ 8 * y := by
    have h1 : Real.log k = 8 * Real.log y := by
      rw [← w634868, Real.log_pow]; norm_num
    have h2 := Real.log_le_sub_one_of_pos hy0
    linarith
  have w509919 : 0 ≤ Real.log k := Real.log_nonneg hk'
  have hsy : (s : ℝ) ≤ y ^ 6 := by
    have h1 : (s : ℝ) ^ 4 < (y ^ 6) ^ 4 := by
      have : (s : ℝ) ^ 4 < (k : ℝ) ^ 3 := by exact_mod_cast hs
      calc (s : ℝ) ^ 4 < (k : ℝ) ^ 3 := this
        _ = (y ^ 6) ^ 4 := by rw [← w634868]; ring
    exact ((pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h1).le
  have hyc : 1071 < c * y := by
    have h1 : 1071 / c < y := by
      have : (1071 / c) ^ 8 < y ^ 8 := by rw [w634868]; exact hK
      exact (pow_lt_pow_iff_left₀ (by positivity) hy0.le (by norm_num)).1 this
    rwa [div_lt_iff₀ hc, mul_comm] at h1
  have w466528 : 1 ≤ y ^ 7 := one_le_pow₀ hy1
  have w486931 : y ≤ y ^ 7 := le_self_pow₀ hy1 (by norm_num)
  have w014304 : Real.log 1024 ≤ 1023 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1024 by norm_num)
    linarith
  have w137697 : Real.log 1024 + k * Real.log a + ((2 * s + 4 : ℕ) : ℝ) * Real.log k
      < k * Real.log b := by
    have h1 : ((2 * s + 4 : ℕ) : ℝ) * Real.log k ≤ (2 * y ^ 6 + 4) * (8 * y) := by
      push_cast
      apply mul_le_mul (by linarith) w890963 w509919 (by positivity)
    have h2 : (2 * y ^ 6 + 4) * (8 * y) = 16 * y ^ 7 + 32 * y := by ring
    have h3 : (k : ℝ) * Real.log b = k * Real.log a + c * y * y ^ 7 := by
      rw [w215133, ← w634868]; ring
    have h4 : 1071 * y ^ 7 < c * y * y ^ 7 := by
      exact mul_lt_mul_of_pos_right hyc (by positivity)
    nlinarith
  have hpos : (0 : ℝ) < 1024 * (a : ℝ) ^ k * (k : ℝ) ^ (2 * s + 4) := by positivity
  rw [← Real.log_lt_log_iff hpos (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow]
  exact w137697

theorem w887224 {a b : ℕ} (hab : a < b) : ∃ K : ℕ, ∀ k ≥ K, ∀ H : ℕ, H * H < k ^ 3 →
    64 * (k + 1) ^ 4 * a ^ k * H ^ Nat.sqrt H < b ^ k := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · refine ⟨1, fun k hk H _ => ?_⟩
    rw [zero_pow (by omega), mul_zero, zero_mul]
    exact pow_pos (by omega) k
  · refine ⟨⌈((1071 / (Real.log b - Real.log a)) ^ 8 : ℝ)⌉₊ + 1, fun k hk H hH => ?_⟩
    have w578897 : 1 ≤ k := by omega
    have w284538 : ((1071 / (Real.log b - Real.log a)) ^ 8 : ℝ) < k := by
      have h1 := Nat.le_ceil ((1071 / (Real.log b - Real.log a)) ^ 8 : ℝ)
      have h2 : (⌈((1071 / (Real.log b - Real.log a)) ^ 8 : ℝ)⌉₊ : ℝ) + 1 ≤ k := by
        exact_mod_cast hk
      linarith
    set s := Nat.sqrt H with w333378
    have w944985 : s * s ≤ H := Nat.sqrt_le H
    have w122819 : s ^ 4 < k ^ 3 := by
      calc s ^ 4 = (s * s) * (s * s) := by ring
        _ ≤ H * H := Nat.mul_le_mul w944985 w944985
        _ < k ^ 3 := hH
    have w119781 : H ≤ k ^ 2 := by
      by_contra h
      push Not at h
      have h1 : k ^ 2 * k ^ 2 < H * H := Nat.mul_lt_mul'' h h
      have h2 : k ^ 3 ≤ k ^ 2 * k ^ 2 := by
        calc k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right w578897 (by norm_num)
          _ = k ^ 2 * k ^ 2 := by ring
      exact absurd hH (not_lt.2 (h2.trans h1.le))
    have h1 : 64 * (k + 1) ^ 4 ≤ 1024 * k ^ 4 := by
      have : (k + 1) ^ 4 ≤ (2 * k) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      calc 64 * (k + 1) ^ 4 ≤ 64 * (2 * k) ^ 4 := Nat.mul_le_mul_left _ this
        _ = 1024 * k ^ 4 := by ring
    have h2 : H ^ s ≤ k ^ (2 * s) := by
      calc H ^ s ≤ (k ^ 2) ^ s := Nat.pow_le_pow_left w119781 s
        _ = k ^ (2 * s) := by rw [← pow_mul]
    have h3 : 1024 * a ^ k * k ^ (2 * s + 4) < b ^ k := by
      have := w373557 ha hab w578897 w122819 w284538
      exact_mod_cast this
    calc 64 * (k + 1) ^ 4 * a ^ k * H ^ s ≤ 1024 * k ^ 4 * a ^ k * k ^ (2 * s) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) h2
      _ = 1024 * a ^ k * k ^ (2 * s + 4) := by ring
      _ < b ^ k := h3

end w387988
