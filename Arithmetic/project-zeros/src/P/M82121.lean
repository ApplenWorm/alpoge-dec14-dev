module
public import P.M77118

@[expose] public section

noncomputable section
namespace w883580.Field.v690086.w299945

theorem v818318 {S t u c r : ℝ} {k Y P d H : ℕ} (hS : 100 ≤ S) (hu : S⁻¹ = u) (hc : c ^ 10 ≤ S)
    (hc1 : 100 ≤ c) (w110546 : 1 ≤ d) (ht : S ^ (300 * d) ≤ t) (hk : S ^ (300 * d) ≤ (k : ℝ))
    (hY : ((k : ℝ) * t) ^ (300 * d) ≤ Y) (w768970 : Y < P) (w485201 : r = (Y : ℝ) ^ ((d : ℝ)⁻¹))
    (w239445 : H = ⌊r * u ^ 200⌋₊) :
    (1 ≤ H ∧ k ≤ H ∧ 2 * H ^ d + k + 1 ≤ P ∧ 3 * c ^ 2 * (H : ℝ) ≤ r ∧
      (2 * c ^ 3 * (H : ℝ)) ^ d < P ∧ 2 * c * r ≤ (Y : ℝ) ^ 2) ∧
      (1 : ℝ) ≤ H ∧ (k : ℝ) ^ 4 * S ^ 800 ≤ 2 * H ∧ r * u ^ 200 ≤ 2 * H ∧ 0 ≤ r ∧ S ^ 1000 ≤ Y := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have w579870 : (1 : ℝ) ≤ d := by exact_mod_cast w110546
  have w994962 : d ≠ 0 := by omega
  have hSd : S ^ 300 ≤ S ^ (300 * d) := pow_le_pow_right₀ hS1 (by omega)
  have ht' : S ^ 300 ≤ t := hSd.trans ht
  have hk' : S ^ 300 ≤ (k : ℝ) := hSd.trans hk
  have w962639 : S ≤ S ^ 300 := le_self_pow₀ hS1 (by norm_num)
  have w578897 : (1 : ℝ) ≤ k := by linarith
  have w038255 : 1 ≤ t := by linarith
  have w240220 : (1 : ℝ) ≤ k * t := one_le_mul_of_one_le_of_one_le w578897 w038255
  have w722820 : (1 : ℝ) ≤ Y := le_trans (one_le_pow₀ w240220) hY
  have w240064 : S * u = 1 := by rw [← hu]; exact mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := by rw [← hu]; exact inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have w415429 : ∀ a b : ℕ, S ^ (b + a) * u ^ a = S ^ b := fun a b => by
    rw [pow_add, mul_assoc, ← mul_pow, w240064, one_pow, mul_one]
  have w138506 : ∀ b : ℕ, S * u ^ (b + 1) = u ^ b := fun b => by
    rw [pow_add, pow_one, mul_comm (u ^ b), ← mul_assoc, w240064, one_mul]
  have w974735 : ∀ m m' : ℕ, m ≤ m' → u ^ m' ≤ u ^ m := fun m m' h =>
    pow_le_pow_of_le_one hu0.le (by linarith) h
  have hc0 : 0 ≤ c := by linarith
  have w234599 : c ≤ S := (le_self_pow₀ (by linarith) (by norm_num : 10 ≠ 0)).trans hc
  have w009678 : c ^ 2 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 10)).trans hc
  have w435752 : (0 : ℝ) ≤ k * t := by linarith
  have w666504 : S ^ 600 ≤ (k : ℝ) * t := by
    have e : S ^ 600 = S ^ 300 * S ^ 300 := by rw [← pow_add]
    rw [e]; exact mul_le_mul hk' ht' (by positivity) (by positivity)
  have w145984 : ((k : ℝ) * t) ^ 300 ≤ r := by
    have e : (((k : ℝ) * t) ^ 300) ^ d ≤ Y := by rw [← pow_mul]; exact hY
    rw [w485201]
    calc ((k : ℝ) * t) ^ 300 = ((((k : ℝ) * t) ^ 300) ^ d) ^ ((d : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (pow_nonneg w435752 _) w994962).symm
      _ ≤ (Y : ℝ) ^ ((d : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg (pow_nonneg w435752 _) _) e (by positivity)
  have w488809 : r ≤ Y := by
    rw [w485201]
    calc (Y : ℝ) ^ ((d : ℝ)⁻¹) ≤ (Y : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le w722820 (inv_le_one_of_one_le₀ w579870)
      _ = Y := Real.rpow_one _
  have hrd : r ^ d = Y := by rw [w485201]; exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) w994962
  have hr0 : 0 ≤ r := by rw [w485201]; positivity
  have hrk : (k : ℝ) ^ 4 * S ^ 1000 ≤ r := by
    have e1 : (k : ℝ) ^ 4 ≤ ((k : ℝ) * t) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) w038255) 4
    have e2 : S ^ 1000 ≤ ((k : ℝ) * t) ^ 296 :=
      calc S ^ 1000 ≤ S ^ (600 * 296) := pow_le_pow_right₀ hS1 (by norm_num)
        _ = (S ^ 600) ^ 296 := pow_mul S 600 296
        _ ≤ ((k : ℝ) * t) ^ 296 := pow_le_pow_left₀ (by positivity) w666504 296
    calc (k : ℝ) ^ 4 * S ^ 1000 ≤ ((k : ℝ) * t) ^ 4 * ((k : ℝ) * t) ^ 296 :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = ((k : ℝ) * t) ^ 300 := by rw [← pow_add]
      _ ≤ r := w145984
  have w963490 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ w578897 (by norm_num)
  have w987562 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ w578897
  have w117125 : S ≤ S ^ 1000 := le_self_pow₀ hS1 (by norm_num)
  have w123738 : S ^ 1000 ≤ r := le_trans (le_mul_of_one_le_left (by positivity) w987562) hrk
  have w936261 : S ^ 1000 ≤ Y := w123738.trans w488809
  have w597482 : (0 : ℝ) < Y := by linarith
  have w917051 : 100 * (k : ℝ) ≤ Y := by
    have := mul_le_mul w963490 (show (100 : ℝ) ≤ S ^ 1000 by linarith) (by norm_num) (by positivity)
    linarith
  have hh : (k : ℝ) ^ 4 * S ^ 800 ≤ r * u ^ 200 := by
    have e2 : S ^ 1000 * u ^ 200 = S ^ 800 := w415429 200 800
    calc (k : ℝ) ^ 4 * S ^ 800 = (k : ℝ) ^ 4 * S ^ 1000 * u ^ 200 := by rw [mul_assoc, e2]
      _ ≤ r * u ^ 200 := mul_le_mul_of_nonneg_right hrk (pow_nonneg hu0.le 200)
  have w209507 : (100 : ℝ) ≤ S ^ 800 := le_trans hS (le_self_pow₀ hS1 (by norm_num))
  have w397532 : (k : ℝ) ^ 4 * 100 ≤ (k : ℝ) ^ 4 * S ^ 800 :=
    mul_le_mul_of_nonneg_left w209507 (by positivity)
  have w004599 : (100 : ℝ) ≤ r * u ^ 200 := by linarith
  have hH : (H : ℝ) ≤ r * u ^ 200 := by
    rw [w239445]; exact Nat.floor_le (mul_nonneg hr0 (pow_nonneg hu0.le _))
  have w837062 : r * u ^ 200 < (H : ℝ) + 1 := by rw [w239445]; exact Nat.lt_floor_add_one _
  have w119855 : (1 : ℝ) ≤ H := by linarith
  have w119781 : (k : ℝ) ^ 4 * S ^ 800 ≤ 2 * H := by linarith
  have w830699 : (H : ℝ) ^ d ≤ Y * u ^ 200 :=
    calc (H : ℝ) ^ d ≤ (r * u ^ 200) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hH d
      _ = r ^ d * u ^ (200 * d) := by rw [mul_pow, ← pow_mul]
      _ = Y * u ^ (200 * d) := by rw [hrd]
      _ ≤ Y * u ^ 200 := mul_le_mul_of_nonneg_left (w974735 200 (200 * d) (by omega)) w597482.le
  have w551070 : u ^ 200 ≤ 1 / 100 := by
    have := w974735 1 200 (by norm_num); rw [pow_one] at this; linarith
  have w747348 : 1 ≤ H := by exact_mod_cast w119855
  have w583709 : k ≤ H := by rw [w239445]; apply Nat.le_floor; linarith
  have w462446 : 2 * H ^ d + k + 1 ≤ P := by
    have w835395 : Y + 1 ≤ P := w768970
    have w949736 : (Y : ℝ) + 1 ≤ P := by exact_mod_cast w835395
    have e1 := mul_le_mul_of_nonneg_left w551070 w597482.le
    exact_mod_cast (show 2 * (H : ℝ) ^ d + k + 1 ≤ P by linarith)
  have w810668 : 3 * c ^ 2 * (H : ℝ) ≤ r := by
    have e1 : c ^ 2 * (H : ℝ) ≤ S * (r * u ^ 200) := mul_le_mul w009678 hH (Nat.cast_nonneg _) hS0.le
    have e : S * u ^ 200 = u ^ 199 := w138506 199
    have e2 : S * (r * u ^ 200) = r * u ^ 199 := by rw [← e]; ring
    have w694113 : u ^ 199 ≤ 1 / 100 := by
      have := w974735 1 199 (by norm_num); rw [pow_one] at this; linarith
    have w033666 := mul_le_mul_of_nonneg_left w694113 hr0
    linarith
  have w623347 : 2 * c * r ≤ (Y : ℝ) ^ 2 := by
    have w109726 : 2 * S ≤ S ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hS0.le
    have hS2 : S ^ 2 ≤ S ^ 1000 := pow_le_pow_right₀ hS1 (by norm_num)
    have w957186 : 2 * c ≤ Y := by linarith
    calc 2 * c * r ≤ (Y : ℝ) * Y := mul_le_mul w957186 w488809 hr0 w597482.le
      _ = (Y : ℝ) ^ 2 := (sq _).symm
  have w355749 : (2 * c ^ 3 * (H : ℝ)) ^ d < P := by
    have hc3 : c ^ 3 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 3 ≤ 10)).trans hc
    have e0 : 0 ≤ 2 * c ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hc0 3)
    have e1 : 2 * c ^ 3 * (H : ℝ) ≤ 2 * c ^ 3 * (r * u ^ 200) := mul_le_mul_of_nonneg_left hH e0
    have e2 : 2 * c ^ 3 * (r * u ^ 200) = 2 * c ^ 3 * u ^ 200 * r := by ring
    have e : S * u ^ 200 = u ^ 199 := w138506 199
    have w694113 : 2 * c ^ 3 * u ^ 200 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hc3 (pow_nonneg hu0.le 200)
      have := w974735 1 199 (by norm_num); rw [pow_one] at this; linarith
    have w033666 : 0 ≤ 2 * c ^ 3 * u ^ 200 := mul_nonneg e0 (pow_nonneg hu0.le _)
    calc (2 * c ^ 3 * (H : ℝ)) ^ d ≤ (2 * c ^ 3 * u ^ 200 * r) ^ d :=
          pow_le_pow_left₀ (mul_nonneg e0 (Nat.cast_nonneg _)) (e1.trans e2.le) d
      _ = (2 * c ^ 3 * u ^ 200) ^ d * r ^ d := mul_pow _ _ _
      _ ≤ 1 * r ^ d := mul_le_mul_of_nonneg_right (pow_le_one₀ w033666 w694113) (pow_nonneg hr0 _)
      _ = Y := by rw [one_mul, hrd]
      _ < P := by exact_mod_cast w768970
  exact ⟨⟨w747348, w583709, w462446, w810668, w355749, w623347⟩, w119855, w119781, by linarith, hr0, w936261⟩

theorem w991761 {S u c τ η x₀ x₁ l : ℝ} {d : ℕ} (hS : 100 ≤ S) (hu : S⁻¹ = u) (hc : c ^ 10 ≤ S)
    (hc1 : 100 ≤ c) (hd : (d : ℝ) ≤ c) (w783849 : 0 ≤ x₀) (h0 : x₀ ≤ u ^ 1000) (w754179 : 0 ≤ x₁)
    (h1 : x₁ ≤ u ^ 1000) (hl : l ≤ S / 2) (w353366 : τ = 4 * x₀ + 4 * d * (8 * c ^ 7 * u ^ 200 + x₁))
    (eη : η = 2 * Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * (2 * l + 2))) :
    0 ≤ τ ∧ τ ≤ u ^ 190 ∧ η ≤ 4 * u ^ 73 := by
  have hS0 : 0 < S := by linarith
  have w240064 : S * u = 1 := by rw [← hu]; exact mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := by rw [← hu]; exact inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have key : ∀ a b : ℕ, S ^ a * u ^ (b + a) = u ^ b := fun a b => by
    rw [pow_add, mul_comm (u ^ b), ← mul_assoc, ← mul_pow, w240064, one_pow, one_mul]
  have w138506 : ∀ b : ℕ, S * u ^ (b + 1) = u ^ b := fun b => by
    have := key 1 b; rwa [pow_one] at this
  have w974735 : ∀ m m' : ℕ, m ≤ m' → u ^ m' ≤ u ^ m := fun m m' h =>
    pow_le_pow_of_le_one hu0.le (by linarith) h
  have w387345 : ∀ m e : ℕ, u ^ (m + e) ≤ u ^ m * (1 / 100) ^ e := fun m e => by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 e) (pow_nonneg hu0.le m)
  have hc0 : 0 ≤ c := by linarith
  have w234599 : c ≤ S := (le_self_pow₀ (by linarith) (by norm_num : 10 ≠ 0)).trans hc
  have w704080 : c ^ 7 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 7 ≤ 10)).trans hc
  have w317364 : (d : ℝ) ≤ S := hd.trans w234599
  have w966046 : 0 ≤ 8 * c ^ 7 * u ^ 200 + x₁ :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hc0 7)) (pow_nonneg hu0.le 200)) w754179
  have w551961 : 0 ≤ τ := by
    rw [w353366]; exact add_nonneg (by linarith) (mul_nonneg (by positivity) w966046)
  have hτ : τ ≤ 40 * u ^ 198 := by
    rw [w353366]
    have e1 : c ^ 7 * u ^ 200 ≤ S * u ^ 200 := mul_le_mul_of_nonneg_right w704080 (pow_nonneg hu0.le _)
    have hX : 8 * c ^ 7 * u ^ 200 + x₁ ≤ 8 * S * u ^ 200 + u ^ 1000 := by linarith
    have h4 := mul_le_mul (show 4 * (d : ℝ) ≤ 4 * S by linarith) hX w966046 (by linarith)
    have e2 : 4 * S * (8 * S * u ^ 200 + u ^ 1000) = 32 * (S ^ 2 * u ^ 200) + 4 * (S * u ^ 1000) := by
      ring
    have w694113 : S ^ 2 * u ^ 200 = u ^ 198 := key 2 198
    have w033666 : S * u ^ 1000 = u ^ 999 := w138506 999
    have w574061 := w974735 198 999 (by norm_num)
    have w727708 := w974735 198 1000 (by norm_num)
    linarith
  have w898594 : τ ≤ u ^ 196 := by
    have e : u ^ 198 ≤ u ^ 196 * (1 / 100) ^ 2 := w387345 196 2; have := pow_pos hu0 196
    linarith
  have w957119 : τ ≤ u ^ 190 := by
    have e : u ^ 198 ≤ u ^ 190 * (1 / 100) ^ 8 := w387345 190 8; have := pow_pos hu0 190
    linarith
  have hrp : τ ^ ((3 : ℝ) / 4) ≤ u ^ 147 := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (u ^ 196) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow w551961 w898594 (by norm_num)
      _ = u ^ 147 := by
          rw [show u ^ 196 = (u ^ 49) ^ 4 by ring, ← Real.rpow_natCast (u ^ 49) 4,
            ← Real.rpow_mul (by positivity)]
          norm_num
          ring
  refine ⟨w551961, w957119, ?_⟩
  rw [eη]
  have hs : Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * (2 * l + 2)) ≤ 2 * u ^ 73 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by have := pow_pos hu0 73; linarith, ?_⟩
    have e1 : τ * (2 * l + 2) ≤ u ^ 196 * (S + 2) :=
      calc _ ≤ τ * (S + 2) := mul_le_mul_of_nonneg_left (by linarith) w551961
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

end w883580.Field.v690086.w299945
