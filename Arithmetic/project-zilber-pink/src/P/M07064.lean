module

public import Mathlib

@[expose] public section

namespace w357961.v816579.w410888

theorem w739441 {u N n : ℕ} {C : ℝ} (hu : 1 ≤ u) (hn : 1 ≤ n) (hC : 1 ≤ C)
    (hN : 400 * (C * n) ≤ N) :
    (1 : ℝ) / 2 ^ (N / 100 + 1) + 3 ^ N * (1 / 2 ^ (1100 * u)) ^ (N / 100 + 1) *
      (2 ^ (8 * u)) ^ (N - (N / 100 + 1)) ≤
      Real.exp (-C * n) := by
  set m := N / 100 with hm
  have w194011 : N ≤ 100 * m + 99 := by omega
  have w083233 : 3 ^ N * 2 ^ (8 * u * (N - (m + 1))) * 2 ^ (m + 1) ≤ 2 ^ (1100 * u * (m + 1)) :=
    calc 3 ^ N * 2 ^ (8 * u * (N - (m + 1))) * 2 ^ (m + 1)
        ≤ 4 ^ N * 2 ^ (8 * u * N) * 2 ^ (m + 1) := by gcongr <;> omega
      _ = 2 ^ (2 * N + 8 * u * N + (m + 1)) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
      _ ≤ 2 ^ (1100 * u * (m + 1)) :=
        Nat.pow_le_pow_right (by norm_num)
          (by nlinarith [Nat.mul_le_mul_left u w194011, Nat.mul_le_mul_left m hu])
  have h2 : (3 : ℝ) ^ N * (1 / 2 ^ (1100 * u)) ^ (m + 1) * (2 ^ (8 * u)) ^ (N - (m + 1)) ≤
      1 / 2 ^ (m + 1) := by
    rw [one_div_pow, ← pow_mul, ← pow_mul, le_div_iff₀ (by positivity)]
    calc _ = (3 ^ N * 2 ^ (8 * u * (N - (m + 1))) * 2 ^ (m + 1)) / (2 : ℝ) ^ (1100 * u * (m + 1))
          := by ring
      _ ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast w083233)
  have w177481 : 1 ≤ C * n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have w463900 : C * n ≤ m * Real.log 2 := by
    have h1 : (N : ℝ) ≤ 100 * m + 99 := by exact_mod_cast w194011
    have w078760 : 3 * (C * n) ≤ m := by linarith
    have : C * n ≤ 3 * (C * n) * Real.log 2 := by nlinarith [Real.log_two_gt_d9]
    nlinarith [mul_le_mul_of_nonneg_right w078760 (Real.log_pos one_lt_two).le]
  have w354342 : Real.exp (C * n) ≤ 2 ^ m :=
    calc Real.exp (C * n) ≤ Real.exp (m * Real.log 2) := Real.exp_le_exp.2 w463900
      _ = 2 ^ m := by rw [Real.exp_nat_mul, Real.exp_log two_pos]
  calc _ ≤ 1 / (2 : ℝ) ^ (m + 1) + 1 / 2 ^ (m + 1) := by linarith
    _ = 1 / 2 ^ m := by rw [pow_succ]; ring
    _ ≤ (Real.exp (C * n))⁻¹ := by rw [one_div]; exact inv_anti₀ (Real.exp_pos _) w354342
    _ = Real.exp (-C * n) := by rw [neg_mul, Real.exp_neg]

theorem w189980 (K a : ℝ) (hK : 0 ≤ K) (ha : 1 ≤ a) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℝ, ∀ C ≥ (1 : ℝ), ∀ n : ℝ,
    n₀ * C ^ 3 ≤ n → K * C ^ 2 * Real.log (a * n) ≤ η * n := by
  set M := max 1 (K * (Real.log a + 3) / η) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hKM : K * (Real.log a + 3) ≤ η * M := by
    have := le_max_right 1 (K * (Real.log a + 3) / η)
    rw [div_le_iff₀ hη] at this
    linarith
  refine ⟨M ^ 3, fun C hC n hn => ?_⟩
  have w143865 : 0 ≤ n := le_trans (mul_nonneg (pow_nonneg (by linarith) 3)
    (pow_nonneg (by linarith) 3)) hn
  obtain ⟨t, w846707, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ^ 3 = n :=
    ⟨n ^ ((3 : ℕ) : ℝ)⁻¹, by positivity, Real.rpow_inv_natCast_pow w143865 (by norm_num)⟩
  have w245137 : M * C ≤ t :=
    le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) w846707 (by rw [mul_pow]; exact hn)
  have w039145 : C ≤ t := by nlinarith
  have hla : 0 ≤ Real.log a := Real.log_nonneg ha
  have w463900 : Real.log (a * t ^ 3) ≤ (Real.log a + 3) * t := by
    rw [Real.log_mul (by linarith : (0 : ℝ) < a).ne' (pow_pos (by linarith) 3).ne',
      Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < t)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 ≤ t) hla]
  calc K * C ^ 2 * Real.log (a * t ^ 3) ≤ K * C ^ 2 * ((Real.log a + 3) * t) :=
        mul_le_mul_of_nonneg_left w463900 (mul_nonneg hK (sq_nonneg C))
    _ = C ^ 2 * t * (K * (Real.log a + 3)) := by ring
    _ ≤ C ^ 2 * t * (η * M) := mul_le_mul_of_nonneg_left hKM (mul_nonneg (sq_nonneg C) w846707)
    _ ≤ η * t ^ 3 := by
      have : M * C ^ 2 ≤ t ^ 2 := by nlinarith [mul_le_mul w245137 w039145 (by linarith) w846707]
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hη.le w846707)]

theorem w727673 (K : ℝ) {η : ℝ} (hη : 0 < η) : ∃ n₀ : ℝ, ∀ n : ℝ, 0 ≤ n → n₀ ≤ n →
    K * n ^ 2 ≤ Real.exp (η * n) := by
  refine ⟨6 * K / η ^ 3, fun n w143865 hn => ?_⟩
  have hK : 6 * K ≤ η ^ 3 * n := by
    rw [div_le_iff₀ (pow_pos hη 3)] at hn
    linarith
  have := Real.pow_div_factorial_le_exp (η * n) (mul_nonneg hη.le w143865) 3
  rw [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]] at this
  nlinarith [mul_le_mul_of_nonneg_left hK (sq_nonneg n)]

theorem v708517 {u k n g : ℕ} (hu : 1 ≤ u) (hn : 1 ≤ n) (hk : k ≤ 2 * n) :
    ((((k + 1) ^ 3) ^ g ^ 2 * (u * k + 1) ^ g ^ 2 : ℕ) : ℝ) ≤
      Real.exp (4 * g ^ 2 * Real.log (3 * u * n)) := by
  have w916552 : n ≤ u * n := Nat.le_mul_of_pos_left n hu
  have w083233 : ((k + 1) ^ 3) ^ g ^ 2 * (u * k + 1) ^ g ^ 2 ≤ (3 * u * n) ^ (4 * g ^ 2) :=
    calc _ ≤ ((3 * u * n) ^ 3) ^ g ^ 2 * (3 * u * n) ^ g ^ 2 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by nlinarith) 3) _)
            (Nat.pow_le_pow_left (by nlinarith [Nat.mul_le_mul_left u hk]) _)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have hpos : (0 : ℝ) < 3 * u * n := by positivity
  rw [show (4 * (g : ℝ) ^ 2) = ((4 * g ^ 2 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul,
    Real.exp_log hpos]
  exact_mod_cast w083233

theorem v319376 {κ h k n u X : ℝ} (hκ : 0 ≤ κ) (hh : 0 < h) (hk : 0 ≤ k) (hu : 0 ≤ u)
    (hhk : 100 * (h * k) ≤ 101 * n)
    (hX : X ≤ 208 / 100 * u * (k * (κ * h) ^ 2) * Real.log 2) :
    √2 / (2 * h) * X + 4 * (κ * h) * (3 * (k * u * Real.log 2)) ≤
      u * (n * ((3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2)) := by
  have hL := Real.log_pos one_lt_two
  have hs : √2 ≤ 1415 / 1000 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have h1 : √2 / (2 * h) * X ≤ √2 * (104 / 100) * (κ ^ 2 * (u * (h * k) * Real.log 2)) :=
    calc _ ≤ √2 / (2 * h) * (208 / 100 * u * (k * (κ * h) ^ 2) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hX (div_nonneg (Real.sqrt_nonneg _) (by linarith))
      _ = _ := by field_simp <;> ring
  have w307765 : 0 ≤ u * (h * k) * Real.log 2 := mul_nonneg (mul_nonneg hu (mul_nonneg hh.le hk)) hL.le
  have hA := mul_le_mul_of_nonneg_right hs (mul_nonneg (sq_nonneg κ) w307765)
  have hn : 0 ≤ n := by nlinarith [mul_nonneg hh.le hk]
  have hQ : u * (h * k) * Real.log 2 ≤ 101 / 100 * (u * n * Real.log 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hhk (mul_nonneg hu hL.le)]
  have w435131 : 0 ≤ u * n * Real.log 2 := mul_nonneg (mul_nonneg hu hn) hL.le
  nlinarith [mul_le_mul_of_nonneg_left hQ (sq_nonneg κ), mul_le_mul_of_nonneg_left hQ hκ,
    mul_nonneg (sq_nonneg κ) w435131, mul_nonneg hκ w435131]

end w357961.v816579.w410888
