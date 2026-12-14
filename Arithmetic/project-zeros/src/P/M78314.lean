module
public import P.M24752
public import P.M48366

@[expose] public section

noncomputable section

namespace w920300.v359527.w664613.w260021

open w883580

theorem w432481 {sc : w816080} (hT : w648824.w841544 sc) {c : ℕ} (hc : 2000 ≤ c) {Θ : ℝ} (hΘ : 1 ≤ Θ)
    {r m : ℕ} (w670618 : m ≤ r) {q q' N₁ : ℕ} [NeZero q] [NeZero q'] [NeZero N₁]
    (hq' : (N₁ : ℝ) * Θ ^ ((c : ℝ) * Θ) ≤ q') (hq : (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q)
    (w142431 : Real.log q ^ c ≤ sc.T) :
    (q' : ℝ) ≤ q ∧ 3 ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 ≤ q ∧
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Real.log N₁ ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      1 ≤ Real.log q ∧ ∀ c' : ℕ, c' ≤ c → Real.log q ^ c' ≤ sc.T := by
  have w017283 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  generalize sc.T = T at w017283 hq w142431 ⊢
  have w957931 : (10 : ℝ) ≤ T :=
    ((pow_one (10 : ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans w017283
  have h2 : (2 : ℝ) ≤ T ^ (1 / 2000 : ℝ) := by
    have w209487 : (2 : ℝ) ^ 2000 ≤ T :=
      ((pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 2000).trans
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 2000 ≤ 5000))).trans w017283
    calc (2 : ℝ) = ((2 : ℝ) ^ 2000) ^ (((2000 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
      _ ≤ T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) w209487 (by positivity)
      _ = T ^ (1 / 2000 : ℝ) := by norm_num
  clear w017283
  have w857782 : (1 : ℝ) ≤ T := le_trans (by norm_num) w957931
  have w404670 : (0 : ℝ) < T := by linarith
  have w693152 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have hN1 : (1 : ℝ) ≤ N₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁)
  have w444890 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  have w337249 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ w857782
  have hfac : (1 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) * T ^ 10 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le w444890 hr1) w337249
  have w402867 : (q' : ℝ) ≤ q := by
    calc (q' : ℝ) = q' * 1 := (mul_one _).symm
      _ ≤ q' * (3 ^ r * ((r : ℝ) + 1) * T ^ 10) := mul_le_mul_of_nonneg_left hfac (by linarith)
      _ = q' * 3 ^ r * (r + 1) * T ^ 10 := by ring
      _ ≤ q := hq
  have w097701 : T ^ 10 ≤ (q : ℝ) := by
    calc T ^ 10 = 1 * T ^ 10 := (one_mul _).symm
      _ ≤ (q' * 3 ^ r * ((r : ℝ) + 1)) * T ^ 10 :=
          mul_le_mul_of_nonneg_right
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le w693152 w444890) hr1)
            (by linarith)
      _ ≤ q := hq
  have w595725 : T ≤ (q : ℝ) := (le_self_pow₀ w857782 (by norm_num)).trans w097701
  have w502370 : 1 ≤ Real.log q := by
    have he : Real.exp 1 ≤ (q : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log q := Real.log_le_log (Real.exp_pos 1) he
  have w462571 : ∀ c' : ℕ, c' ≤ c → Real.log q ^ c' ≤ T := fun c' hc' =>
    (pow_le_pow_right₀ w502370 hc').trans w142431
  have hc0 : c ≠ 0 := by omega
  have hlq : Real.log q ≤ T ^ (1 / 2000 : ℝ) := by
    have h1 : Real.log q ≤ T ^ ((c : ℝ)⁻¹) := by
      calc Real.log q = (Real.log q ^ c) ^ ((c : ℝ)⁻¹) :=
            (Real.pow_rpow_inv_natCast (by linarith) hc0).symm
        _ ≤ T ^ ((c : ℝ)⁻¹) :=
            Real.rpow_le_rpow (pow_nonneg (by linarith) _) w142431 (by positivity)
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le w857782 ?_)
    rw [one_div]
    apply inv_anti₀ (by norm_num : (0 : ℝ) < 2000)
    exact_mod_cast hc
  have hsplit : T ^ (1 / 1000 : ℝ) = T ^ (1 / 2000 : ℝ) * T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add w404670]
    norm_num
  have w226118 : Real.log q' ≤ Real.log q := Real.log_le_log (by linarith) w402867
  have hsum : Real.log q + Real.log q' ≤ T ^ (1 / 1000 : ℝ) := by
    rw [hsplit]
    nlinarith
  have w410287 : (N₁ : ℝ) ≤ q' := by
    have w731313 : (1 : ℝ) ≤ Θ ^ ((c : ℝ) * Θ) :=
      Real.one_le_rpow hΘ (mul_nonneg (Nat.cast_nonneg c) (by linarith))
    calc (N₁ : ℝ) = N₁ * 1 := (mul_one _).symm
      _ ≤ N₁ * Θ ^ ((c : ℝ) * Θ) := mul_le_mul_of_nonneg_left w731313 (by linarith)
      _ ≤ q' := hq'
  have w450847 : 0 ≤ Real.log q' := Real.log_nonneg w693152
  have w160814 : Real.log N₁ ≤ Real.log q := Real.log_le_log (by linarith) (w410287.trans w402867)
  have h3 : (3 : ℝ) ^ m ≤ 3 ^ r := pow_le_pow_right₀ (by norm_num) w670618
  have hm : (m : ℝ) + 1 ≤ r + 1 := by
    have : (m : ℝ) ≤ r := by exact_mod_cast w670618
    linarith
  refine ⟨w402867, ?_, hsum, by linarith, w502370, w462571⟩
  calc 3 ^ m * ((m : ℝ) + 1) * q' * T ^ 10 = (3 ^ m * ((m : ℝ) + 1)) * (q' * T ^ 10) := by ring
    _ ≤ (3 ^ r * ((r : ℝ) + 1)) * (q' * T ^ 10) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h3 hm (by positivity) (by positivity))
          (mul_nonneg (by linarith) (by linarith))
    _ = q' * 3 ^ r * (r + 1) * T ^ 10 := by ring
    _ ≤ q := hq

end w920300.v359527.w664613.w260021

end
