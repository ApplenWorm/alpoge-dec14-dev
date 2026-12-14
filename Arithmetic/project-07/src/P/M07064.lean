module

public import Mathlib

@[expose] public section

namespace w357961.v816579.w410888

theorem w739441 {u N n : ℕ} {C : ℝ} (hu : 1 ≤ u) (hn : 1 ≤ n) (hC : 1 ≤ C) (hN : 400 * (C * n) ≤ N) :
    (1 : ℝ) / 2 ^ (N / 100 + 1) + 3 ^ N * (1 / 2 ^ (1100 * u)) ^ (N / 100 + 1) * (2 ^ (8 * u)) ^ (N - (N / 100 + 1)) ≤
      Real.exp (-C * n) := by
  set A := N / 100 + 1 with hA
  have hAN : N ≤ 100 * A := by omega
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have w177481 : 1 ≤ C * n := one_le_mul_of_one_le_of_one_le hC hn'
  have hN' : 400 ≤ N := by
    have : (400 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have h2 : (3 : ℝ) ^ N * (1 / 2 ^ (1100 * u)) ^ A * (2 ^ (8 * u)) ^ (N - A) ≤ 1 / 2 ^ A := by
    have w694113 : (3 : ℝ) ^ N ≤ 2 ^ (2 * N) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) N
    have w734877 : ((2 : ℝ) ^ (8 * u)) ^ (N - A) ≤ 2 ^ (8 * u * N) := by
      rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have ex : 2 * N + 8 * u * N + A ≤ 1100 * u * A := by
      have h1 : A ≤ N := by omega
      have h3 : N ≤ u * N := Nat.le_mul_of_pos_left N hu
      have h4 : u * N ≤ u * (100 * A) := Nat.mul_le_mul_left u hAN
      nlinarith
    calc (3 : ℝ) ^ N * (1 / 2 ^ (1100 * u)) ^ A * (2 ^ (8 * u)) ^ (N - A)
        ≤ 2 ^ (2 * N) * (1 / 2 ^ (1100 * u)) ^ A * 2 ^ (8 * u * N) := by gcongr
      _ = 2 ^ (2 * N + 8 * u * N + A) / 2 ^ (1100 * u * A) * (1 / 2 ^ A) := by
        rw [one_div_pow, ← pow_mul, pow_add, pow_add]; field_simp
      _ ≤ 1 * (1 / 2 ^ A) := by
        gcongr
        exact div_le_one_of_le₀ (pow_le_pow_right₀ one_le_two ex) (by positivity)
      _ = 1 / 2 ^ A := one_mul _
  have h3 : (1 : ℝ) / 2 ^ A + 1 / 2 ^ A = Real.exp (-((N / 100 : ℕ) * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, hA, pow_succ]; field_simp; norm_num
  have h4 : (N : ℝ) ≤ 100 * ((N / 100 : ℕ) + 1) := by exact_mod_cast hAN
  have h5 := Real.log_two_gt_d9
  refine (add_le_add le_rfl h2).trans (h3.trans_le (Real.exp_le_exp.2 ?_))
  have w911673 : 3 * (C * n) ≤ (N / 100 : ℕ) := by linarith
  nlinarith

theorem w189980 (K a : ℝ) (hK : 0 ≤ K) (ha : 1 ≤ a) {η : ℝ} (hη : 0 < η) : ∃ n₀ : ℝ, ∀ C ≥ (1 : ℝ), ∀ n : ℝ,
    n₀ * C ^ 3 ≤ n → K * C ^ 2 * Real.log (a * n) ≤ η * n := by
  have hla : 0 ≤ Real.log a := Real.log_nonneg ha
  obtain ⟨M, hM1, hM⟩ : ∃ M : ℝ, 1 ≤ M ∧ K * (Real.log a + 3) ≤ η * M :=
    ⟨max 1 (K * (Real.log a + 3) / η), le_max_left .., (div_le_iff₀' hη).1 (le_max_right ..)⟩
  refine ⟨M ^ 3, fun C hC n hn => ?_⟩
  have w006444 : 1 ≤ M * C := one_le_mul_of_one_le_of_one_le hM1 hC
  have w143865 : 0 ≤ n := le_trans (by positivity) hn
  obtain ⟨t, w846707, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ n = t ^ 3 :=
    ⟨n ^ ((3 : ℕ) : ℝ)⁻¹, by positivity, (Real.rpow_inv_natCast_pow w143865 (by norm_num)).symm⟩
  have ht : M * C ≤ t := by
    rw [← mul_pow] at hn
    exact le_of_pow_le_pow_left₀ (by norm_num) w846707 hn
  have w038255 : 1 ≤ t := w006444.trans ht
  have w463900 : Real.log (a * t ^ 3) ≤ (Real.log a + 3) * t := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le w038255)
    push_cast
    nlinarith
  have w039145 : C ≤ t := le_trans (le_mul_of_one_le_left (by positivity) hM1) ht
  calc K * C ^ 2 * Real.log (a * t ^ 3) ≤ K * C ^ 2 * ((Real.log a + 3) * t) := by gcongr
    _ = K * (Real.log a + 3) * (C * C * t) := by ring
    _ ≤ η * M * (C * C * t) := by gcongr
    _ = η * (M * C * C * t) := by ring
    _ ≤ η * (t * t * t) := by gcongr
    _ = η * t ^ 3 := by ring

theorem w727673 (K : ℝ) {η : ℝ} (hη : 0 < η) : ∃ n₀ : ℝ, ∀ n : ℝ, 0 ≤ n → n₀ ≤ n →
    K * n ^ 2 ≤ Real.exp (η * n) := by
  refine ⟨6 * K / η ^ 3, fun n w143865 hn => ?_⟩
  have h1 : 6 * K ≤ η ^ 3 * n := (div_le_iff₀' (by positivity)).1 hn
  have h2 := Real.pow_div_factorial_le_exp (η * n) (by positivity) 3
  refine le_trans ?_ h2
  rw [le_div_iff₀ (by positivity)]
  calc K * n ^ 2 * (Nat.factorial 3 : ℕ) = 6 * K * n ^ 2 := by norm_num [Nat.factorial]; ring
    _ ≤ η ^ 3 * n * n ^ 2 := by gcongr
    _ = (η * n) ^ 3 := by ring

theorem v708517 {u k n g : ℕ} (hu : 1 ≤ u) (hn : 1 ≤ n) (hk : k ≤ 2 * n) :
    ((((k + 1) ^ 3) ^ g ^ 2 * (u * k + 1) ^ g ^ 2 : ℕ) : ℝ) ≤ Real.exp (4 * g ^ 2 * Real.log (3 * u * n)) := by
  have h1 : u * k + 1 ≤ 3 * u * n := by
    have := Nat.mul_le_mul_left u hk
    have := Nat.mul_pos hu hn
    nlinarith
  have h2 : k + 1 ≤ 3 * u * n := le_trans (by nlinarith) h1
  have h3 : ((k + 1) ^ 3) ^ g ^ 2 * (u * k + 1) ^ g ^ 2 ≤ (3 * u * n) ^ (4 * g ^ 2) := by
    calc _ ≤ ((3 * u * n) ^ 3) ^ g ^ 2 * (3 * u * n) ^ g ^ 2 := by gcongr
      _ = _ := by rw [← mul_pow, ← pow_succ, ← pow_mul]
  have h4 : (0 : ℝ) < 3 * u * n := by positivity
  calc _ ≤ (((3 * u * n) ^ (4 * g ^ 2) : ℕ) : ℝ) := by exact_mod_cast h3
    _ = Real.exp (4 * g ^ 2 * Real.log (3 * u * n)) := by
      rw [← Real.exp_log (x := ((_ : ℕ) : ℝ)) (by positivity)]; push_cast; rw [Real.log_pow]; push_cast; rfl

theorem v319376 {κ h k n u X : ℝ} (hκ : 0 ≤ κ) (hh : 0 < h) (hk : 0 ≤ k) (hu : 0 ≤ u) (hhk : 100 * (h * k) ≤ 101 * n)
    (hX : X ≤ 208 / 100 * u * (k * (κ * h) ^ 2) * Real.log 2) :
    √2 / (2 * h) * X + 4 * (κ * h) * (3 * (k * u * Real.log 2)) ≤
      u * (n * ((3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2)) := by
  have w079641 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hs : √2 ≤ 1415 / 1000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hn : 0 ≤ n := by nlinarith [mul_nonneg hh.le hk]
  have h1 : √2 / (2 * h) * X ≤ 1415 / 1000 / (2 * h) * (208 / 100 * u * (k * (κ * h) ^ 2) * Real.log 2) :=
    (mul_le_mul_of_nonneg_left hX (by positivity)).trans (by gcongr)
  have hw : 0 ≤ u * Real.log 2 := by positivity
  calc _ ≤ 1415 / 1000 / (2 * h) * (208 / 100 * u * (k * (κ * h) ^ 2) * Real.log 2) +
        4 * (κ * h) * (3 * (k * u * Real.log 2)) := by gcongr
    _ = u * Real.log 2 * ((14716 / 10000 * κ ^ 2 + 12 * κ) * (h * k)) := by field_simp; ring
    _ ≤ u * Real.log 2 * ((14716 / 10000 * κ ^ 2 + 12 * κ) * (101 / 100 * n)) := by
      gcongr u * Real.log 2 * (_ * ?_)
      linarith
    _ ≤ u * Real.log 2 * ((3 / 2 * κ ^ 2 + 13 * κ) * n) := by
      gcongr u * Real.log 2 * ?_
      nlinarith [mul_nonneg (sq_nonneg κ) hn, mul_nonneg hκ hn]
    _ = _ := by ring

end w357961.v816579.w410888
