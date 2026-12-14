module
public import Mathlib

@[expose] public section

namespace w883580.w994280

theorem w300367 {X S : ℝ} (hX : 0 ≤ X) (h : X ^ 4 ≤ S) : X ≤ S ^ ((1 : ℝ) / 4) := by
  calc X = (X ^ 4) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX]; norm_num
    _ ≤ S ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h (by norm_num)

theorem w736860 {m ℓ : ℝ} {h : ℕ} (hm0 : 0 < m) (hℓ : 1 ≤ ℓ) (hA : (2 : ℝ) ^ h ≤ 2 * m ^ 6)
    (w496657 : Real.log m ≤ ℓ) : (h : ℝ) ≤ 10 * ℓ := by
  have h1 : (h : ℝ) * Real.log 2 ≤ Real.log 2 + 6 * Real.log m := by
    have := Real.log_le_log (by positivity) hA
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    push_cast at this
    linarith
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_two_lt_d9
  have h4 : (h : ℝ) * 0.6931471803 ≤ h * Real.log 2 :=
    mul_le_mul_of_nonneg_left h2.le (Nat.cast_nonneg h)
  linarith

theorem w972812 {Y : ℕ} {S ℓ : ℝ} (w722820 : (1 : ℝ) ≤ Y) (hS : 100 ≤ S) (hℓ : 200 ≤ ℓ)
    (w146394 : Real.log Y ≤ ℓ) (w702144 : Real.log S ≤ ℓ) :
    ∃ b : ℕ, 0 < b ∧ 16 * (Y : ℝ) * S ^ 21 ≤ b ∧ (b : ℝ) ≤ 2 ^ 25 * Y * S ^ 21 ∧
      Real.log b ≤ 30 * (200 * ℓ) := by
  refine ⟨16 * Y * ⌈S⌉₊ ^ 21, ?_, ?_, ?_, ?_⟩
  · have : 0 < Y := by exact_mod_cast (show (0 : ℝ) < Y by linarith)
    have : 0 < ⌈S⌉₊ := Nat.ceil_pos.mpr (by linarith)
    positivity
  · push_cast
    have : S ≤ (⌈S⌉₊ : ℝ) := Nat.le_ceil _
    gcongr
  · push_cast
    have hc : (⌈S⌉₊ : ℝ) ≤ 2 * S := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ S)
      linarith
    calc 16 * (Y : ℝ) * (⌈S⌉₊ : ℝ) ^ 21 ≤ 16 * Y * (2 * S) ^ 21 := by gcongr
      _ = 2 ^ 25 * Y * S ^ 21 := by ring
  · have hc : (⌈S⌉₊ : ℝ) ≤ 2 * S := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ S)
      linarith
    have w435326 : ((16 * Y * ⌈S⌉₊ ^ 21 : ℕ) : ℝ) ≤ 2 ^ 25 * Y * S ^ 21 := by
      push_cast
      calc 16 * (Y : ℝ) * (⌈S⌉₊ : ℝ) ^ 21 ≤ 16 * Y * (2 * S) ^ 21 := by gcongr
        _ = 2 ^ 25 * Y * S ^ 21 := by ring
    have hpos : (0 : ℝ) < ((16 * Y * ⌈S⌉₊ ^ 21 : ℕ) : ℝ) := by
      push_cast
      have : (1 : ℝ) ≤ (⌈S⌉₊ : ℝ) := le_trans (by linarith) (Nat.le_ceil S)
      positivity
    have h1 := Real.log_le_log hpos w435326
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by linarith),
      Real.log_pow, Real.log_pow] at h1
    have := Real.log_two_lt_d9
    push_cast at h1 ⊢
    linarith

theorem w820414 {q h : ℕ} {S ℓ : ℝ} (w094685 : (1 : ℝ) ≤ q) (hS : 1 ≤ S) (hℓ : 1 ≤ ℓ)
    (w702144 : Real.log S ≤ ℓ) (w812004 : (h : ℝ) ≤ 10 * ℓ) :
    (q : ℝ) ≤ ((q * ⌈S ^ 20⌉₊ ^ (2 * h) : ℕ) : ℝ) ∧ ∃ D₁ : ℝ, 0 ≤ D₁ ∧ D₁ ≤ 420 * ℓ ^ 2 ∧
      Real.log ((q * ⌈S ^ 20⌉₊ ^ (2 * h) : ℕ) : ℝ) = Real.log q + D₁ := by
  have w933922 : (1 : ℝ) ≤ (⌈S ^ 20⌉₊ : ℝ) := (one_le_pow₀ hS).trans (Nat.le_ceil _)
  have w527565 : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ S ^ 20)
    have := one_le_pow₀ hS (n := 20)
    linarith
  have hR : ((q * ⌈S ^ 20⌉₊ ^ (2 * h) : ℕ) : ℝ) = q * (⌈S ^ 20⌉₊ : ℝ) ^ (2 * h) := by push_cast; ring
  refine ⟨?_, ((2 * h : ℕ) : ℝ) * Real.log (⌈S ^ 20⌉₊ : ℝ), ?_, ?_, ?_⟩
  · rw [hR]; exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ w933922)
  · have := Real.log_nonneg w933922
    positivity
  · have w846386 : Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ 1 + 20 * ℓ :=
      calc Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log (2 * S ^ 20) := Real.log_le_log (by linarith) w527565
        _ = Real.log 2 + 20 * Real.log S := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
        _ ≤ 1 + 20 * ℓ := by have := Real.log_two_lt_d9; linarith
    have := Real.log_nonneg w933922
    push_cast
    calc 2 * (h : ℝ) * Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * (10 * ℓ) * (1 + 20 * ℓ) := by gcongr
      _ ≤ 420 * ℓ ^ 2 := by nlinarith only [hℓ]
  · rw [hR, Real.log_mul (ne_of_gt (by linarith)) (pow_pos (by linarith) _).ne', Real.log_pow]

theorem w334701 {m ℓ S D Λ : ℝ} {h : ℕ} (hm : 10 ^ 6 ≤ m) (hS : m ^ 400 ≤ S) (w364097 : ℓ ≤ m) (w437587 : 0 ≤ Λ) (hΛ : Λ ≤ m) (hD0 : 0 ≤ D) (hD : D ≤ ℓ * m ^ 40)
    (hh : (2 : ℝ) ^ h ≤ 2 * m ^ 6) (w812004 : (h : ℝ) ≤ 10 * ℓ) :
    (2 : ℝ) ^ h / 1 * (Λ * (D / S + (m ^ 40)⁻¹ / (1 / 20) * √(D * (m ^ 40)⁻¹ + 1)) + 3 * h / S) + 1 / S ≤
      (m ^ 30)⁻¹ := by
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hm0 : (0 : ℝ) < m := by linarith
  have w661522 : (0 : ℝ) < m ^ 40 := by positivity
  set x : ℝ := (m ^ 40)⁻¹ with hx
  have hx0 : 0 < x := by positivity
  have hxm : x * m ^ 40 = 1 := inv_mul_cancel₀ w661522.ne'
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  have hxS : m ^ 360 ≤ x * S := by
    calc m ^ 360 = x * m ^ 40 * m ^ 360 := by rw [hxm, one_mul]
      _ = x * m ^ 400 := by ring
      _ ≤ x * S := mul_le_mul_of_nonneg_left hS hx0.le
  have w304552 : 100 * m ≤ m ^ 2 := by
    calc 100 * m ≤ m * m := mul_le_mul_of_nonneg_right (by linarith) hm0.le
      _ = m ^ 2 := by ring
  have w062960 : ∀ k : ℕ, 1 ≤ k → m ≤ m ^ k := fun k hk => le_self_pow₀ hm1 (by omega)
  have h1 : D / S ≤ x := by
    rw [div_le_iff₀ hS0]
    have : m ^ 41 ≤ m ^ 360 := pow_le_pow_right₀ hm1 (by norm_num)
    calc D ≤ ℓ * m ^ 40 := hD
      _ ≤ m * m ^ 40 := mul_le_mul_of_nonneg_right w364097 w661522.le
      _ = m ^ 41 := by ring
      _ ≤ x * S := this.trans hxS
  have w252782 : D * x ≤ m := by
    calc D * x ≤ ℓ * m ^ 40 * x := mul_le_mul_of_nonneg_right hD hx0.le
      _ = ℓ := by rw [mul_assoc, mul_comm (m ^ 40), hxm, mul_one]
      _ ≤ m := w364097
  have h2 : √(D * x + 1) ≤ 2 * m := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    nlinarith only [w252782, hm1]
  have h3 : x / (1 / 20) = 20 * x := by ring
  have hA : Λ * (D / S + x / (1 / 20) * √(D * x + 1)) ≤ 41 * m ^ 2 * x := by
    rw [h3]
    have hnn : 0 ≤ D / S + 20 * x * √(D * x + 1) := by positivity
    calc Λ * (D / S + 20 * x * √(D * x + 1)) ≤ m * (x + 20 * x * (2 * m)) :=
          mul_le_mul hΛ (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))) hnn hm0.le
      _ = (m + 40 * m ^ 2) * x := by ring
      _ ≤ 41 * m ^ 2 * x := by
          apply mul_le_mul_of_nonneg_right _ hx0.le
          nlinarith only [w304552, hm1]
  have hB : 3 * h / S ≤ x := by
    rw [div_le_iff₀ hS0]
    have : m ^ 2 ≤ m ^ 360 := pow_le_pow_right₀ hm1 (by norm_num)
    nlinarith only [w812004, w364097, w304552, this, hxS, hm1]
  have hC : 1 / S ≤ x := by
    rw [div_le_iff₀ hS0]
    have : 1 ≤ m ^ 360 := one_le_pow₀ hm1
    linarith
  have w573379 : x ≤ m ^ 2 * x := le_mul_of_one_le_left hx0.le (one_le_pow₀ hm1)
  have w036682 : (2 : ℝ) ^ h / 1 * (Λ * (D / S + x / (1 / 20) * √(D * x + 1)) + 3 * h / S) + 1 / S ≤
      85 * m ^ 8 * x := by
    rw [div_one]
    have w660186 : Λ * (D / S + x / (1 / 20) * √(D * x + 1)) + 3 * h / S ≤ 42 * m ^ 2 * x := by linarith
    have w096747 : 0 ≤ Λ * (D / S + x / (1 / 20) * √(D * x + 1)) + 3 * h / S := by positivity
    have w683818 : x ≤ m ^ 8 * x := le_mul_of_one_le_left hx0.le (one_le_pow₀ hm1)
    calc (2 : ℝ) ^ h * (Λ * (D / S + x / (1 / 20) * √(D * x + 1)) + 3 * h / S) + 1 / S
        ≤ 2 * m ^ 6 * (42 * m ^ 2 * x) + x := by
          have := mul_le_mul hh w660186 w096747 (by positivity)
          linarith
      _ = 84 * m ^ 8 * x + x := by ring
      _ ≤ 85 * m ^ 8 * x := by linarith
  refine w036682.trans ?_
  have w754179 : 85 * m ^ 8 ≤ m ^ 10 := by
    calc 85 * m ^ 8 ≤ m ^ 2 * m ^ 8 := mul_le_mul_of_nonneg_right (by nlinarith only [w304552, hm1]) (by positivity)
      _ = m ^ 10 := by ring
  have hx' : x = (m ^ 30)⁻¹ * (m ^ 10)⁻¹ := by rw [hx, ← mul_inv]; ring
  rw [hx']
  calc 85 * m ^ 8 * ((m ^ 30)⁻¹ * (m ^ 10)⁻¹) = (m ^ 30)⁻¹ * (85 * m ^ 8 / m ^ 10) := by ring
    _ ≤ (m ^ 30)⁻¹ * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_one (by positivity)]
        exact w754179
    _ = (m ^ 30)⁻¹ := mul_one _

theorem w162687 {m ℓ S G T t z I Λ : ℝ} {h : ℕ} (hm : 10 ^ 6 ≤ m) (w351207 : m ≤ S)
    (hS : 100 ≤ S) (w903318 : S ^ 50 ≤ G) (hT : 2 ≤ T) (w743664 : T ^ 4 ≤ G) (hI0 : 0 ≤ I) (w982066 : I ≤ t)
    (htT : t ≤ T) (w333658 : 0 ≤ z) (hz : z ≤ 2 * m ^ 3) (w437587 : 0 ≤ Λ) (hΛ : Λ ≤ m) (w364097 : ℓ ≤ m)
    (w812004 : (h : ℝ) ≤ 10 * ℓ) :
    z * I + t * (500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 + Λ) + h * S ^ 46 ≤ G := by
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hm0 : (0 : ℝ) < m := by linarith
  have w661522 : (0 : ℝ) < m ^ 40 := by positivity
  have w846707 : 0 ≤ t := hI0.trans w982066
  have w740289 : 500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 ≤ 1 := by
    have w128852 : (10 : ℝ) ^ 6 ≤ m ^ 37 := hm.trans (le_self_pow₀ hm1 (by norm_num))
    have : 200000 * z ≤ m ^ 40 := by
      calc 200000 * z ≤ 200000 * (2 * m ^ 3) := by linarith
        _ = 400000 * m ^ 3 := by ring
        _ ≤ m ^ 37 * m ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = m ^ 40 := by ring
    calc 500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 = 200000 * z / m ^ 40 := by ring
      _ ≤ 1 := by rw [div_le_one w661522]; exact this
  have w578794 : m ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ hm0.le w351207 3
  have h1 : z * I ≤ 2 * S ^ 3 * T := by
    calc z * I ≤ (2 * m ^ 3) * T := mul_le_mul hz (w982066.trans htT) hI0 (by positivity)
      _ ≤ 2 * S ^ 3 * T := by gcongr
  have h2 : t * (500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 + Λ) ≤ 2 * S ^ 3 * T := by
    have w096747 : 0 ≤ 500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 + Λ := by positivity
    have w078760 : 1 + m ≤ 2 * S ^ 3 := by
      have : m ≤ m ^ 3 := le_self_pow₀ hm1 (by norm_num)
      linarith
    calc t * (500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 + Λ) ≤ T * (1 + m) :=
          mul_le_mul htT (by linarith) w096747 (by linarith)
      _ ≤ T * (2 * S ^ 3) := mul_le_mul_of_nonneg_left w078760 (by linarith)
      _ = 2 * S ^ 3 * T := by ring
  have h3 : (h : ℝ) * S ^ 46 ≤ S ^ 48 := by
    have : (h : ℝ) ≤ S ^ 2 := by
      calc (h : ℝ) ≤ 10 * S := by linarith
        _ ≤ S * S := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ = S ^ 2 := by ring
    calc (h : ℝ) * S ^ 46 ≤ S ^ 2 * S ^ 46 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = S ^ 48 := by ring
  have h4 : 4 * S ^ 3 * T ≤ 2 * S ^ 6 + 2 * T ^ 2 := by nlinarith only [sq_nonneg (S ^ 3 - T)]
  have h5 : 2 * (2 * S ^ 6 + S ^ 48) ≤ G := by
    have w911673 : S ^ 6 ≤ S ^ 48 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h7 : 6 * S ^ 48 ≤ S ^ 50 := by
      calc 6 * S ^ 48 ≤ S ^ 2 * S ^ 48 := mul_le_mul_of_nonneg_right (by nlinarith only [hS]) (by positivity)
        _ = S ^ 50 := by ring
    linarith
  have w376869 : 4 * T ^ 2 ≤ G := by
    have w004267 : 4 ≤ T ^ 2 := by nlinarith only [hT]
    have : 4 * T ^ 2 ≤ T ^ 4 :=
      calc 4 * T ^ 2 ≤ T ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_right w004267 (sq_nonneg T)
        _ = T ^ 4 := by ring
    linarith
  linarith

theorem w176768 {m ℓ S t z lq D₁ I Λ M : ℝ} {h : ℕ} (hm : 10 ^ 6 ≤ m) (w351207 : m ≤ S)
    (hS : 100 ≤ S) (hℓ : 200 ≤ ℓ) (w364097 : ℓ ≤ m) (ht : S ^ 50 / 2 ≤ t) (hI0 : 0 ≤ I) (w982066 : I ≤ t)
    (w775185 : z = lq + D₁) (w731726 : D₁ ≤ 420 * ℓ ^ 2) (hz : z ≤ 2 * m ^ 3)
    (hΛ : 1 ≤ Λ) (hM : (200 * ℓ) ^ 2 ≤ M) (w812004 : (h : ℝ) ≤ 10 * ℓ) :
    z * I + t * (500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 + Λ) + h * S ^ 46 ≤ lq * I + t * (Λ * M) := by
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hm0 : (0 : ℝ) < m := by linarith
  have w661522 : (0 : ℝ) < m ^ 40 := by positivity
  have w846707 : 0 ≤ t := hI0.trans w982066
  have w740289 : 500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 ≤ 1 := by
    have w128852 : (10 : ℝ) ^ 6 ≤ m ^ 37 := hm.trans (le_self_pow₀ hm1 (by norm_num))
    have : 200000 * z ≤ m ^ 40 := by
      calc 200000 * z ≤ 200000 * (2 * m ^ 3) := by linarith
        _ = 400000 * m ^ 3 := by ring
        _ ≤ m ^ 37 * m ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = m ^ 40 := by ring
    calc 500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 = 200000 * z / m ^ 40 := by ring
      _ ≤ 1 := by rw [div_le_one w661522]; exact this
  have h1 : z * I ≤ lq * I + 420 * ℓ ^ 2 * t := by
    rw [w775185, add_mul]
    have : D₁ * I ≤ 420 * ℓ ^ 2 * t := mul_le_mul w731726 w982066 hI0 (by positivity)
    linarith
  have h2 : t * (500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 + Λ) ≤ 2 * t * Λ := by
    have : 500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 + Λ ≤ 2 * Λ := by linarith
    calc t * (500 * z * (m ^ 40)⁻¹ / (1 / 20) ^ 2 + Λ) ≤ t * (2 * Λ) := mul_le_mul_of_nonneg_left this w846707
      _ = 2 * t * Λ := by ring
  have h3 : (h : ℝ) * S ^ 46 ≤ t * Λ := by
    have w004599 : (h : ℝ) ≤ S ^ 2 / 2 := by
      calc (h : ℝ) ≤ 10 * S := by linarith
        _ ≤ S * S / 2 := by nlinarith only [hS]
        _ = S ^ 2 / 2 := by ring
    calc (h : ℝ) * S ^ 46 ≤ S ^ 2 / 2 * S ^ 46 := mul_le_mul_of_nonneg_right w004599 (by positivity)
      _ = S ^ 48 / 2 := by ring
      _ ≤ S ^ 50 / 2 := by
          have : S ^ 48 ≤ S ^ 50 := pow_le_pow_right₀ (by linarith) (by norm_num)
          linarith
      _ ≤ t := ht
      _ ≤ t * Λ := le_mul_of_one_le_right w846707 hΛ
  have h4 : 420 * ℓ ^ 2 + 3 ≤ M := by nlinarith only [hM, hℓ]
  have h5 : t * Λ * (420 * ℓ ^ 2 + 3) ≤ t * (Λ * M) := by
    calc t * Λ * (420 * ℓ ^ 2 + 3) ≤ t * Λ * M := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = t * (Λ * M) := by ring
  have w911673 : 420 * ℓ ^ 2 * t ≤ t * Λ * (420 * ℓ ^ 2) := by
    calc 420 * ℓ ^ 2 * t = t * 1 * (420 * ℓ ^ 2) := by ring
      _ ≤ t * Λ * (420 * ℓ ^ 2) := by gcongr
  nlinarith only [h1, h2, h3, h5, w911673]

end w883580.w994280
