module
public import Mathlib

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w883580
namespace w692662

private lemma w424497 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.binEntropy x ≤ 2 * Real.sqrt x + x := by
  rcases h0.eq_or_lt with rfl | hx
  · simp
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ x = r ^ 2 :=
    ⟨Real.sqrt x, Real.sqrt_pos.mpr hx, (Real.sq_sqrt h0).symm⟩
  rw [Real.sqrt_sq hr.le]
  have hy : 0 < 1 - r ^ 2 := by linarith
  have ha : r * -Real.log r ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
    rw [Real.log_inv] at h
    have h' : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
    nlinarith [mul_le_mul_of_nonneg_left h hr.le]
  have hb : (1 - r ^ 2) * -Real.log (1 - r ^ 2) ≤ r ^ 2 := by
    have h := Real.one_sub_inv_le_log_of_pos hy
    have h' : (1 - r ^ 2) * (1 - r ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hy.ne'
    nlinarith [mul_le_mul_of_nonneg_left h hy.le]
  have hc : r ^ 2 * -Real.log (r ^ 2) ≤ 2 * r := by
    rw [Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ 2 * r)]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def]
  linarith

private lemma w039889 {S : ℝ} (hS : S ≠ 0) (a b : ℕ) : S ^ a * S⁻¹ ^ (b + a) = S⁻¹ ^ b := by
  rw [pow_add, mul_comm (S⁻¹ ^ b), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hS, one_pow, one_mul]

private lemma w578385 {S : ℝ} (hS : S ≠ 0) (a b : ℕ) : S ^ (b + a) * S⁻¹ ^ a = S ^ b := by
  rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hS, one_pow, mul_one]


def v259673 (Y : ℕ) (S : ℝ) : ℕ := ⌊(Y : ℝ) * S⁻¹ ^ 200⌋₊

def w099884 (P n N' : ℕ) : ℝ := 2 * (P : ℝ) ^ n / N'

def w593362 (S : ℝ) (P n N' : ℕ) : ℝ :=
  8 * (S + n + 2) * Real.sqrt (Real.binEntropy (4 * w099884 P n N') + 4 * w099884 P n N' * (n * Real.log P))

def w752167 (S : ℝ) (P n Y N' : ℕ) : ℝ :=
  4 * w099884 P n N' + 4 * (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N') + 16 * (v259673 Y S : ℝ) / Y

def w187482 (S : ℝ) (P n Y N' : ℕ) : ℝ :=
  2 * Real.sqrt (3 * w752167 S P n Y N' ^ ((3 : ℝ) / 4) + w752167 S P n Y N' * (2 * Real.log ((Y : ℝ) * N') + 2))

def w759922 (S : ℝ) (k : ℕ) : ℝ := 10 * S ^ 2 * ((k : ℝ)⁻¹ + (k : ℝ)⁻¹)

set_option maxHeartbeats 800000 in
theorem w515679 {S t : ℝ} {k Y N' n P : ℕ} (hS : 100 ≤ S) (ht : S ^ 300 ≤ t) (hk : S ^ 300 ≤ (k : ℝ))
    (hY : ((k : ℝ) * t) ^ 300 ≤ Y) (w768970 : Y < P) (w362913 : (P : ℝ) ≤ Y * (1 + S⁻¹ ^ 300))
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N') (hlq : Real.log ((Y : ℝ) * N') ≤ S / 2) :
    ((n : ℝ) ≤ S ∧ n * Real.log P ≤ S ∧ 1 ≤ t ∧ 3 ≤ k ∧ (k : ℝ) * t ≤ P ∧ Y ≤ P ∧
      Real.sqrt (2 * Real.log ((Y : ℝ) * N')) + 1 ≤ S) ∧
    (1 ≤ v259673 Y S ∧ v259673 Y S ≤ P ∧ v259673 Y S ≤ Y ∧ P ≤ Y + v259673 Y S ∧ 4 * v259673 Y S + k ≤ P ∧
      (P : ℝ) - Y ≤ S⁻¹ ^ 30 * v259673 Y S) ∧
    (2 ≤ Y ∧ 2 ≤ N' ∧ k ≤ v259673 Y S ∧ S ^ 5 ≤ (Y : ℝ)) ∧
    (P ^ n ≤ N' ∧ P ^ (n + 1) ≤ Y * N' ∧ 0 ≤ w099884 P n N' ∧ w099884 P n N' ≤ 1 / 8 ∧ w099884 P n N' ≤ S⁻¹ ^ 20 ∧
      0 ≤ w752167 S P n Y N' ∧ w752167 S P n Y N' ≤ 1) ∧
    (w593362 S P n N' ≤ (S⁻¹ ^ 30) ^ 2 / 4 ∧
      (S⁻¹ ^ 30) ^ 2 / 4 + 2 * w187482 S P n Y N' + w759922 S k ≤ (S⁻¹ ^ 30) ^ 2 ∧ (S⁻¹ ^ 30) ^ 2 ≤ 1 ∧ S⁻¹ ^ 30 ≤ 1) ∧
    (Real.sqrt (10 ^ 6 * S ^ 4 * (S⁻¹ ^ 30 + S⁻¹ ^ 30 + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / v259673 Y S)) ≤
        S⁻¹ ^ 8 / 2 ∧
      (k : ℝ) * (k + 1) / v259673 Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, S⁻¹ = u := ⟨_, rfl⟩
  rw [hu] at w362913 ⊢
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have w240064 : S * u = 1 := by rw [← hu]; exact mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := by rw [← hu]; exact inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have key : ∀ a b : ℕ, S ^ a * u ^ (b + a) = u ^ b := fun a b => by
    rw [← hu]; exact w039889 hS0.ne' a b
  have w415429 : ∀ a b : ℕ, S ^ (b + a) * u ^ a = S ^ b := fun a b => by
    rw [← hu]; exact w578385 hS0.ne' a b
  have w138506 : ∀ b : ℕ, S * u ^ (b + 1) = u ^ b := fun b => by
    have := key 1 b; rwa [pow_one] at this
  have w974735 : ∀ m m' : ℕ, m ≤ m' → u ^ m' ≤ u ^ m := fun m m' h =>
    pow_le_pow_of_le_one hu0.le (by linarith) h
  have w826580 : ∀ m : ℕ, u ^ m ≤ 1 := fun m => pow_le_one₀ hu0.le (by linarith)
  have w387345 : ∀ m d : ℕ, u ^ (m + d) ≤ u ^ m * (1 / 100) ^ d := fun m d => by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 d) (pow_nonneg hu0.le m)
  have w962639 : S ≤ S ^ 300 := le_self_pow₀ hS1 (by norm_num)
  have w578897 : (1 : ℝ) ≤ k := by linarith
  have w038255 : 1 ≤ t := by linarith
  have w666504 : S ^ 600 ≤ (k : ℝ) * t := by
    have e : S ^ 600 = S ^ 300 * S ^ 300 := by rw [← pow_add]
    rw [e]
    exact mul_le_mul hk ht (by positivity) (by positivity)
  have w245841 : (k : ℝ) ^ 4 * S ^ 1000 ≤ Y := by
    have e1 : (k : ℝ) ^ 4 ≤ ((k : ℝ) * t) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) w038255) 4
    have e2 : S ^ 1000 ≤ ((k : ℝ) * t) ^ 296 :=
      calc S ^ 1000 ≤ S ^ (600 * 296) := pow_le_pow_right₀ hS1 (by norm_num)
        _ = (S ^ 600) ^ 296 := pow_mul S 600 296
        _ ≤ ((k : ℝ) * t) ^ 296 := pow_le_pow_left₀ (by positivity) w666504 296
    calc (k : ℝ) ^ 4 * S ^ 1000 ≤ ((k : ℝ) * t) ^ 4 * ((k : ℝ) * t) ^ 296 :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = ((k : ℝ) * t) ^ 300 := by rw [← pow_add]
      _ ≤ Y := hY
  have w963490 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ w578897 (by norm_num)
  have w987562 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ w578897
  have w117125 : S ≤ S ^ 1000 := le_self_pow₀ hS1 (by norm_num)
  have w936261 : S ^ 1000 ≤ Y := le_trans (le_mul_of_one_le_left (by positivity) w987562) w245841
  have w597482 : (0 : ℝ) < Y := by linarith
  have w722820 : (1 : ℝ) ≤ Y := by linarith
  have w917051 : 100 * (k : ℝ) ≤ Y := by
    have := mul_le_mul w963490 (show (100 : ℝ) ≤ S ^ 1000 by linarith) (by norm_num) (by positivity)
    linarith
  have hh : (k : ℝ) ^ 4 * S ^ 800 ≤ Y * u ^ 200 := by
    have e2 : S ^ 1000 * u ^ 200 = S ^ 800 := w415429 200 800
    calc (k : ℝ) ^ 4 * S ^ 800 = (k : ℝ) ^ 4 * S ^ 1000 * u ^ 200 := by rw [mul_assoc, e2]
      _ ≤ Y * u ^ 200 := mul_le_mul_of_nonneg_right w245841 (pow_nonneg hu0.le 200)
  have w209507 : (100 : ℝ) ≤ S ^ 800 := le_trans hS (le_self_pow₀ hS1 (by norm_num))
  have w397532 : (k : ℝ) ^ 4 * 100 ≤ (k : ℝ) ^ 4 * S ^ 800 :=
    mul_le_mul_of_nonneg_left w209507 (by positivity)
  have w004599 : (100 : ℝ) ≤ Y * u ^ 200 := by linarith
  have w767018 : (100 : ℝ) ≤ Y * u ^ 230 := by
    have e : S ^ 1000 * u ^ 230 = S ^ 770 := w415429 230 770
    have e2 : (100 : ℝ) ≤ S ^ 770 := le_trans hS (le_self_pow₀ hS1 (by norm_num))
    have w694113 := mul_le_mul_of_nonneg_right w936261 (pow_nonneg hu0.le 230)
    linarith
  have hH : (v259673 Y S : ℝ) ≤ Y * u ^ 200 := by
    rw [← hu]; exact Nat.floor_le (by positivity)
  have w837062 : Y * u ^ 200 < (v259673 Y S : ℝ) + 1 := by
    rw [← hu]; exact Nat.lt_floor_add_one _
  have w119855 : (1 : ℝ) ≤ v259673 Y S := by linarith
  have w119781 : (k : ℝ) ^ 4 * S ^ 800 ≤ 2 * v259673 Y S := by linarith
  have w110671 : (v259673 Y S : ℝ) ≤ Y := le_trans hH (mul_le_of_le_one_right w597482.le (w826580 200))
  have w401081 : S ^ 800 * u ^ 800 = 1 := by have := key 800 0; rwa [zero_add, pow_zero] at this
  have w348927 : (k : ℝ) ^ 4 * S ^ 800 * u ^ 800 = (k : ℝ) ^ 4 := by rw [mul_assoc, w401081, mul_one]
  have w762211 := mul_le_mul_of_nonneg_right w119781 (pow_nonneg hu0.le 800)
  have w498202 : (Y : ℝ) < P := by exact_mod_cast w768970
  have hP0 : (0 : ℝ) < P := by linarith
  have hP2 : (P : ℝ) ≤ 2 * Y := by
    have := mul_le_mul_of_nonneg_left (show 1 + u ^ 300 ≤ 2 by linarith [w826580 300]) w597482.le
    linarith
  have w194575 : (1 : ℝ) ≤ 2 * Y := by linarith
  have w190203 : (0 : ℝ) < (Y : ℝ) * N' := lt_of_lt_of_le (pow_pos (by linarith) _) hq
  have w667311 : 1 ≤ Real.log (2 * Y) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hln : ((n : ℝ) + 6) * Real.log (2 * Y) ≤ S / 2 := by
    have := Real.log_le_log (pow_pos (by linarith) (n + 6)) hq
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hn : (n : ℝ) + 6 ≤ S / 2 := by
    have := mul_le_mul_of_nonneg_left w667311 (by positivity : (0 : ℝ) ≤ n + 6)
    linarith
  have w683593 : (n : ℝ) * Real.log P ≤ S / 2 := by
    have e := mul_le_mul_of_nonneg_left (Real.log_le_log hP0 hP2) (Nat.cast_nonneg n)
    have e2 : 0 ≤ Real.log (2 * Y) := by linarith
    linarith
  have hN : (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) ≤ N' := by
    have e : (2 * (Y : ℝ)) ^ (n + 6) = (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) * Y := by ring
    have hq' := hq
    rw [e, mul_comm (Y : ℝ) N'] at hq'
    exact le_of_mul_le_mul_right hq' w597482
  have w384043 : (1 : ℝ) ≤ (Y : ℝ) ^ 5 := one_le_pow₀ w722820
  have w110746 : 2 * (Y : ℝ) ≤ 64 * (Y : ℝ) ^ 5 := by
    have := le_self_pow₀ w722820 (show 5 ≠ 0 by norm_num); linarith
  have w008945 : (1 : ℝ) ≤ 64 * (Y : ℝ) ^ 5 := by linarith
  have w663397 : (1 : ℝ) ≤ (2 * (Y : ℝ)) ^ n := one_le_pow₀ w194575
  have w773064 : (P : ℝ) ^ n ≤ (2 * (Y : ℝ)) ^ n := pow_le_pow_left₀ hP0.le hP2 n
  have hN' : (2 * (Y : ℝ)) ^ n ≤ N' := le_trans (le_mul_of_one_le_right (by positivity) w008945) hN
  have w068599 : 64 * (Y : ℝ) ^ 5 ≤ N' := le_trans (le_mul_of_one_le_left (by positivity) w663397) hN
  have w595136 : (0 : ℝ) < N' := by linarith
  have w388665 : 1 ≤ (Y : ℝ) * u ^ 1000 := by
    have e : S ^ 1000 * u ^ 1000 = 1 := by have := key 1000 0; rwa [zero_add, pow_zero] at this
    have := mul_le_mul_of_nonneg_right w936261 (pow_nonneg hu0.le 1000)
    linarith
  have w195143 : u ^ 1000 ≤ 1 / 100 := by
    have := w974735 1 1000 (by norm_num); rw [pow_one] at this; linarith
  have w130717 : w099884 P n N' ≤ u ^ 1000 := by
    unfold w099884
    rw [div_le_iff₀ w595136]
    have e2 := mul_le_mul w110746 w773064 (by positivity) (by positivity)
    have w694113 := mul_le_mul_of_nonneg_right hN (pow_nonneg hu0.le 1000)
    calc 2 * (P : ℝ) ^ n ≤ 2 * (P : ℝ) ^ n * (Y * u ^ 1000) :=
          le_mul_of_one_le_right (by positivity) w388665
      _ = 2 * Y * P ^ n * u ^ 1000 := by ring
      _ ≤ 64 * Y ^ 5 * (2 * Y) ^ n * u ^ 1000 := mul_le_mul_of_nonneg_right e2 (by positivity)
      _ ≤ u ^ 1000 * N' := by linarith
  have w326376 : 0 ≤ w099884 P n N' := by unfold w099884; positivity
  have w238992 : 4 * (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N') ≤ 4 * u ^ 1000 := by
    rw [div_le_iff₀ w190203]
    have e1 : (P : ℝ) ^ (n + 1) ≤ (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) := by
      rw [pow_succ]
      exact mul_le_mul w773064 (by linarith) (by positivity) (by positivity)
    have w033666 := mul_le_mul_of_nonneg_left w388665 w595136.le
    linarith
  have w303042 : 16 * (v259673 Y S : ℝ) / Y ≤ 16 * u ^ 200 := by
    rw [div_le_iff₀ w597482]; linarith
  have w198348 : w752167 S P n Y N' ≤ 24 * u ^ 200 := by
    unfold w752167
    have := w974735 200 1000 (by norm_num)
    linarith
  have w190697 : 0 ≤ w752167 S P n Y N' := by unfold w752167 w099884; positivity
  have w898594 : w752167 S P n Y N' ≤ u ^ 196 := by
    have e : u ^ 200 ≤ u ^ 196 * (1 / 100) ^ 4 := w387345 196 4
    have := pow_pos hu0 196
    linarith
  have hx0 : 0 ≤ 4 * w099884 P n N' := by linarith
  have hx1 : 4 * w099884 P n N' ≤ 4 * u ^ 1000 := by linarith
  have hsx : Real.sqrt (4 * w099884 P n N') ≤ 2 * u ^ 500 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e : (2 * u ^ 500) ^ 2 = 4 * u ^ 1000 := by ring
    rw [e]; exact hx1
  have w023342 := w424497 hx0 (by linarith)
  have hinner : Real.binEntropy (4 * w099884 P n N') + 4 * w099884 P n N' * (n * Real.log P) ≤
      16 * u ^ 498 := by
    have e1 := mul_le_mul_of_nonneg_left (show (n : ℝ) * Real.log P ≤ S by linarith) hx0
    have e2 := mul_le_mul_of_nonneg_right hx1 hS0.le
    have w694113 : S * u ^ 1000 = u ^ 999 := w138506 999
    have w033666 := w974735 498 500 (by norm_num)
    have w574061 := w974735 498 999 (by norm_num)
    have w727708 := w974735 498 1000 (by norm_num)
    linarith
  have w707163 : w593362 S P n N' ≤ (u ^ 30) ^ 2 / 4 := by
    unfold w593362
    have hs : Real.sqrt (Real.binEntropy (4 * w099884 P n N') + 4 * w099884 P n N' * (n * Real.log P)) ≤
        4 * u ^ 249 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by have := pow_pos hu0 249; linarith, ?_⟩
      have e : (4 * u ^ 249) ^ 2 = 16 * u ^ 498 := by ring
      rw [e]; exact hinner
    have hA : S + n + 2 ≤ 3 * S := by linarith
    have e := mul_le_mul hA hs (Real.sqrt_nonneg _) (by linarith)
    have e2 : S * u ^ 249 = u ^ 248 := w138506 248
    have w694113 := w974735 62 248 (by norm_num)
    have w033666 : u ^ 62 ≤ u ^ 60 * (1 / 100) ^ 2 := w387345 60 2
    have w574061 : (u ^ 30) ^ 2 = u ^ 60 := by ring
    have w727708 := pow_pos hu0 60
    linarith
  have hrp : w752167 S P n Y N' ^ ((3 : ℝ) / 4) ≤ u ^ 147 := by
    calc w752167 S P n Y N' ^ ((3 : ℝ) / 4) ≤ (u ^ 196) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow w190697 w898594 (by norm_num)
      _ = u ^ 147 := by
          rw [show u ^ 196 = (u ^ 49) ^ 4 by ring, ← Real.rpow_natCast (u ^ 49) 4,
            ← Real.rpow_mul (by positivity)]
          norm_num
          ring
  have w034696 : w187482 S P n Y N' ≤ 4 * u ^ 73 := by
    unfold w187482
    have hs : Real.sqrt (3 * w752167 S P n Y N' ^ ((3 : ℝ) / 4) +
        w752167 S P n Y N' * (2 * Real.log ((Y : ℝ) * N') + 2)) ≤ 2 * u ^ 73 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by have := pow_pos hu0 73; linarith, ?_⟩
      have e1 : w752167 S P n Y N' * (2 * Real.log ((Y : ℝ) * N') + 2) ≤ u ^ 196 * (S + 2) :=
        calc _ ≤ w752167 S P n Y N' * (S + 2) :=
              mul_le_mul_of_nonneg_left (by linarith) w190697
          _ ≤ u ^ 196 * (S + 2) := mul_le_mul_of_nonneg_right w898594 (by linarith)
      have e2 : S * u ^ 196 = u ^ 195 := w138506 195
      have w694113 := w974735 148 195 (by norm_num)
      have w033666 := w974735 148 196 (by norm_num)
      have w574061 : u ^ 148 ≤ u ^ 147 * (1 / 100) ^ 1 := w387345 147 1
      have w727708 := w974735 146 147 (by norm_num)
      have w586233 : (2 * u ^ 73) ^ 2 = 4 * u ^ 146 := by ring
      rw [w586233]
      linarith
    linarith
  have hki : (k : ℝ)⁻¹ ≤ u ^ 300 := by
    rw [← hu, inv_pow]; exact inv_anti₀ (pow_pos hS0 300) hk
  have hti : t⁻¹ ≤ u ^ 300 := by
    rw [← hu, inv_pow]; exact inv_anti₀ (pow_pos hS0 300) ht
  have w686919 : w759922 S k ≤ 20 * u ^ 298 := by
    unfold w759922
    have e : S ^ 2 * u ^ 300 = u ^ 298 := key 2 298
    have := mul_le_mul_of_nonneg_left hki (sq_nonneg S)
    linarith
  have w809222 : (k : ℝ) ^ 3 / v259673 Y S ≤ 2 * u ^ 800 := by
    rw [div_le_iff₀ (by linarith)]
    have w694113 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ w578897 (by norm_num)
    linarith
  have w179759 : Real.sqrt (10 ^ 6 * S ^ 4 * (u ^ 30 + u ^ 30 + (k : ℝ)⁻¹ + t⁻¹ +
      (k : ℝ) ^ 3 / v259673 Y S)) ≤ u ^ 8 / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsum : u ^ 30 + u ^ 30 + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / v259673 Y S ≤ 3 * u ^ 30 := by
      have e1 := w974735 31 300 (by norm_num)
      have e2 := w974735 31 800 (by norm_num)
      have w694113 : u ^ 31 ≤ u ^ 30 * (1 / 100) ^ 1 := w387345 30 1
      have w033666 := pow_pos hu0 30
      linarith
    have e : S ^ 4 * u ^ 30 = u ^ 26 := key 4 26
    have e2 := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 10 ^ 6 * S ^ 4 by positivity)
    have w694113 : u ^ 26 ≤ u ^ 16 * (1 / 100) ^ 10 := w387345 16 10
    have w033666 := pow_pos hu0 16
    have w574061 : (u ^ 8 / 2) ^ 2 = u ^ 16 / 4 := by ring
    rw [w574061]
    linarith
  have w671499 : (k : ℝ) * (k + 1) / v259673 Y S * (20 * S ^ 2) ≤ u ^ 8 / 2 := by
    have w058584 : (k : ℝ) * (k + 1) / v259673 Y S ≤ 4 * u ^ 800 := by
      rw [div_le_iff₀ (by linarith)]
      have w694113 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ w578897 (by norm_num)
      have w033666 : (k : ℝ) ≤ (k : ℝ) ^ 2 := le_self_pow₀ w578897 (by norm_num)
      linarith
    have e : S ^ 2 * u ^ 800 = u ^ 798 := key 2 798
    have e1 := mul_le_mul_of_nonneg_right w058584 (show (0 : ℝ) ≤ 20 * S ^ 2 by positivity)
    have e2 := w974735 10 798 (by norm_num)
    have w694113 : u ^ 10 ≤ u ^ 8 * (1 / 100) ^ 2 := w387345 8 2
    have w033666 := pow_pos hu0 8
    linarith
  refine ⟨⟨by linarith, by linarith, w038255, ?_, ?_, w768970.le, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, w326376, by linarith, ?_, w190697, ?_⟩,
    ⟨w707163, ?_, pow_le_one₀ (by positivity) (w826580 30), w826580 30⟩, w179759, w671499⟩
  · exact_mod_cast (show (3 : ℝ) ≤ k by linarith)
  · have e1 : (1 : ℝ) ≤ (k : ℝ) * t := one_le_mul_of_one_le_of_one_le w578897 w038255
    have e2 : (k : ℝ) * t ≤ ((k : ℝ) * t) ^ 300 := le_self_pow₀ e1 (by norm_num)
    linarith
  · have e : Real.sqrt (2 * Real.log ((Y : ℝ) * N')) ≤ S - 1 := by
      rw [Real.sqrt_le_iff]
      have e1 : (S - 1) ^ 2 - S = (S - 3) * S + 1 := by ring
      have e2 : 0 ≤ (S - 3) * S := mul_nonneg (by linarith) hS0.le
      exact ⟨by linarith, by linarith⟩
    linarith
  · exact_mod_cast w119855
  · exact_mod_cast (show (v259673 Y S : ℝ) ≤ P by linarith)
  · exact_mod_cast w110671
  · have e1 := w974735 201 300 (by norm_num)
    have w694113 : u ^ 201 ≤ u ^ 200 * (1 / 100) ^ 1 := w387345 200 1
    have e2 := mul_le_mul_of_nonneg_left (e1.trans w694113) w597482.le
    exact_mod_cast (show (P : ℝ) ≤ Y + v259673 Y S by linarith)
  · have e0 : u ^ 200 ≤ 1 / 100 := by
      have := w974735 1 200 (by norm_num); rw [pow_one] at this; linarith
    have e1 := mul_le_mul_of_nonneg_left e0 w597482.le
    exact_mod_cast (show 4 * (v259673 Y S : ℝ) + k ≤ P by linarith)
  · have e1 := w974735 231 300 (by norm_num)
    have w694113 : u ^ 231 ≤ u ^ 230 * (1 / 100) ^ 1 := w387345 230 1
    have w033666 := mul_le_mul_of_nonneg_left (e1.trans w694113) w597482.le
    have w574061 := mul_le_mul_of_nonneg_left w837062.le (pow_nonneg hu0.le 30)
    have w586233 := w826580 30
    linarith
  · exact_mod_cast (show (2 : ℝ) ≤ Y by linarith)
  · exact_mod_cast (show (2 : ℝ) ≤ N' by linarith)
  · unfold v259673
    apply Nat.le_floor
    rw [hu]
    linarith
  · have := pow_le_pow_right₀ hS1 (show 5 ≤ 1000 by norm_num); linarith
  · exact_mod_cast w773064.trans hN'
  · exact_mod_cast (pow_le_pow_left₀ hP0.le hP2 (n + 1)).trans
      ((pow_le_pow_right₀ w194575 (by omega)).trans hq)
  · exact w130717.trans (w974735 20 1000 (by norm_num))
  · have := w826580 196; linarith
  · have e1 := w974735 61 73 (by norm_num)
    have e2 := w974735 61 298 (by norm_num)
    have w694113 : u ^ 61 ≤ u ^ 60 * (1 / 100) ^ 1 := w387345 60 1
    have w574061 : (u ^ 30) ^ 2 = u ^ 60 := by ring
    have w727708 := pow_pos hu0 60
    rw [w574061]
    linarith

end w692662
end w883580
