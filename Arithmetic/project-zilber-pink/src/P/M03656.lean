module
public import Mathlib

@[expose] public section

noncomputable section
namespace w883580.w452109

theorem w028157 {C n : ℕ} {S T hi : ℝ} {Y q : ℕ} (hC : 1 ≤ C) (hS : 100 ≤ S) (hhi : 1 ≤ hi)
    (hn : 1 ≤ n) (w981415 : n * Real.log (2 * Y) ≤ T) (hY : (hi * S) ^ C ≤ Y) (hq : (Y : ℝ) ^ n * (hi * S) ^ C ≤ q)
    (w679150 : (q : ℝ) ≤ Real.exp T) :
    (C : ℝ) ≤ T ∧ (n : ℝ) ≤ T ∧ Real.log (2 * Y) ≤ T ∧ 100 ≤ (Y : ℝ) ∧ Real.log hi ≤ T := by
  have w926722 : 100 ≤ hi * S := by nlinarith
  have w782654 : hi * S ≤ (hi * S) ^ C := le_self_pow₀ (by linarith) (by omega)
  have w053764 : (100 : ℝ) ≤ Y := by linarith
  have w515559 : 1 ≤ (Y : ℝ) ^ n := one_le_pow₀ (by linarith)
  have w937401 : (hi * S) ^ C ≤ q := le_trans (le_mul_of_one_le_left (by positivity) w515559) hq
  have w463900 : (C : ℝ) * Real.log (hi * S) ≤ T := by
    rw [← Real.log_pow]
    calc Real.log ((hi * S) ^ C) ≤ Real.log (Real.exp T) := Real.log_le_log (by positivity) (w937401.trans w679150)
      _ = T := Real.log_exp T
  have w239942 : ∀ x : ℝ, 100 ≤ x → 1 ≤ Real.log x := fun x hx => by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have w821773 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have w604852 := w239942 _ w926722
  have w108215 := w239942 (2 * Y) (by linarith)
  refine ⟨?_, ?_, ?_, w053764, ?_⟩
  · exact (le_mul_of_one_le_right (by positivity) w604852).trans w463900
  · exact (le_mul_of_one_le_right (by positivity) w108215).trans w981415
  · exact (le_mul_of_one_le_left (by linarith) hn1).trans w981415
  · calc Real.log hi ≤ Real.log (hi * S) := Real.log_le_log (by linarith) (by nlinarith)
      _ ≤ C * Real.log (hi * S) := le_mul_of_one_le_left (by linarith) w821773
      _ ≤ T := w463900

theorem w481702 {P Y ζ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hY : 0 ≤ Y) (hζ : 0 ≤ ζ) (w443280 : n * ζ ≤ 1)
    (hP0 : 0 ≤ P) (hP : P ≤ Y * (1 + ζ)) : P ≤ 2 * Y ∧ P ^ n ≤ 3 * Y ^ n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hζ1 : ζ ≤ 1 := by nlinarith
  refine ⟨by nlinarith, ?_⟩
  have h1 : (1 + ζ) ^ n ≤ Real.exp (n * ζ) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ζ]) n
  have h2 : Real.exp (n * ζ) ≤ 3 := by
    calc Real.exp (n * ζ) ≤ Real.exp 1 := Real.exp_le_exp.mpr w443280
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc P ^ n ≤ (Y * (1 + ζ)) ^ n := pow_le_pow_left₀ hP0 hP n
    _ = Y ^ n * (1 + ζ) ^ n := mul_pow _ _ _
    _ ≤ Y ^ n * 3 := by gcongr; exact h1.trans h2
    _ = 3 * Y ^ n := by ring

theorem w636412 {c C : ℕ} {S T hi : ℝ} (hC : 3000 * (c + 1) ^ 2 + 60000 ≤ C) (hT : 100 ≤ T)
    (w364377 : (C : ℝ) ≤ T) (hTS : T ^ C ≤ S) (hhi : 1 ≤ hi) (w785646 : Real.log hi ≤ T) (hS : 100 ≤ S) :
    100 ≤ T ^ 24 ∧ (T ^ 24) ^ 50 ≤ (hi * (T ^ 24) ^ (c + 20)) ^ 3 ∧
      Real.log ((hi * (T ^ 24) ^ (c + 20)) ^ 3) ≤ T ^ 24 ∧
      ((hi * (T ^ 24) ^ (c + 20)) ^ 3) ^ 1000 ≤ (hi * S) ^ C ∧ T ^ 24 ≤ S ∧
      Real.log ((hi * (T ^ 24) ^ (c + 20)) ^ 3) ≤ T ^ 2 ∧ Real.log (T ^ 24) ≤ T ^ 2 ∧
      12 * (T ^ 24) ^ 20 ≤ (hi * S) ^ C := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w404670 : (0 : ℝ) < T := by linarith
  have w772902 : 3000 * (c + 20) ≤ C := by nlinarith
  have w137343 : 481 ≤ C := by nlinarith
  have hcR : (72 * (c : ℝ) + 1443) ≤ T := by
    have : 72 * c + 1443 ≤ C := by nlinarith
    exact le_trans (by exact_mod_cast this) w364377
  have w714916 : T ≤ T ^ 24 := le_self_pow₀ w857782 (by norm_num)
  have w507653 : (1 : ℝ) ≤ T ^ 24 := one_le_pow₀ w857782
  have w622488 : T ^ 24 ≤ S := (pow_le_pow_right₀ w857782 (by omega)).trans hTS
  have w926722 : 1 ≤ hi * S := by nlinarith
  have w154330 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos w404670).trans (by linarith)
  have w817782 : Real.log ((hi * (T ^ 24) ^ (c + 20)) ^ 3) = 3 * (Real.log hi + ((c : ℝ) + 20) * (24 * Real.log T)) := by
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have w726199 : Real.log ((hi * (T ^ 24) ^ (c + 20)) ^ 3) ≤ (72 * (c : ℝ) + 1443) * T := by
    rw [w817782]
    have h0 : 0 ≤ Real.log T := Real.log_nonneg w857782
    have : ((c : ℝ) + 20) * (24 * Real.log T) ≤ ((c : ℝ) + 20) * (24 * T) := by gcongr
    nlinarith
  have w414016 : (72 * (c : ℝ) + 1443) * T ≤ T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hcR w404670.le
  have w944431 : T ^ 2 ≤ T ^ 24 := pow_le_pow_right₀ w857782 (by norm_num)
  refine ⟨by linarith, ?_, by linarith, ?_, w622488, by linarith, ?_, ?_⟩
  · calc (T ^ 24) ^ 50 ≤ (T ^ 24) ^ (3 * (c + 20)) := pow_le_pow_right₀ w507653 (by omega)
      _ = ((T ^ 24) ^ (c + 20)) ^ 3 := by ring
      _ ≤ (hi * (T ^ 24) ^ (c + 20)) ^ 3 := by gcongr; exact le_mul_of_one_le_left (by positivity) hhi
  · calc ((hi * (T ^ 24) ^ (c + 20)) ^ 3) ^ 1000 ≤ ((hi * S ^ (c + 20)) ^ 3) ^ 1000 := by gcongr
      _ ≤ (((hi * S) ^ (c + 20)) ^ 3) ^ 1000 := by
          gcongr
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (le_self_pow₀ hhi (by omega)) (by positivity)
      _ = (hi * S) ^ (3000 * (c + 20)) := by ring
      _ ≤ (hi * S) ^ C := pow_le_pow_right₀ w926722 w772902
  · rw [Real.log_pow]; push_cast
    calc 24 * Real.log T ≤ 24 * T := by linarith
      _ ≤ T * T := by nlinarith
      _ = T ^ 2 := by ring
  · calc 12 * (T ^ 24) ^ 20 ≤ T * (T ^ 24) ^ 20 := by gcongr; linarith
      _ = T ^ 481 := by ring
      _ ≤ T ^ C := pow_le_pow_right₀ w857782 w137343
      _ ≤ S := hTS
      _ ≤ hi * S := le_mul_of_one_le_left (by linarith) hhi
      _ ≤ (hi * S) ^ C := le_self_pow₀ w926722 (by omega)

theorem w182443 {T : ℝ} {j : ℕ} (hT : 100 ≤ T) (w415066 : (j : ℝ) ≤ T) :
    ((((4 * j + 2) ^ 3 : ℕ)) : ℝ) ≤ T ^ 5 ∧ 2 ≤ ⌈300 * ((((4 * j + 2) ^ 3 : ℕ)) : ℝ) * T ^ 3⌉₊ ∧
      (((2 * ⌈300 * ((((4 * j + 2) ^ 3 : ℕ)) : ℝ) * T ^ 3⌉₊ + 5 : ℕ)) : ℝ) ≤ T ^ 10 ∧
      j ≤ 2 * ⌈300 * ((((4 * j + 2) ^ 3 : ℕ)) : ℝ) * T ^ 3⌉₊ + 5 ∧
      20 / (1 / (12 * T ^ 3)) * ((((4 * j + 2) ^ 3 : ℕ)) : ℝ) / 4 ≤ T ^ 24 ∧
      1 / (2 * (⌈300 * ((((4 * j + 2) ^ 3 : ℕ)) : ℝ) * T ^ 3⌉₊ : ℝ)) ≤
        1 / (12 * T ^ 3) / (50 * ((((4 * j + 2) ^ 3 : ℕ)) : ℝ)) := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w404670 : (0 : ℝ) < T := by linarith
  set N : ℝ := ((((4 * j + 2) ^ 3 : ℕ)) : ℝ) with w902749
  have w751008 : N = (4 * (j : ℝ) + 2) ^ 3 := by simp [w902749]
  have w393059 : (8 : ℝ) ≤ N := by
    rw [w751008]; have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ (4 * (j : ℝ) + 2) ^ 3 := by gcongr; linarith
  have w944431 : (10000 : ℝ) ≤ T ^ 2 := by nlinarith
  have w443466 : N ≤ T ^ 5 := by
    rw [w751008]
    calc (4 * (j : ℝ) + 2) ^ 3 ≤ (5 * T) ^ 3 := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) j]
      _ = 125 * T ^ 3 := by ring
      _ ≤ T ^ 2 * T ^ 3 := by gcongr; linarith
      _ = T ^ 5 := by ring
  have w828013 : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ w857782
  set B : ℕ := ⌈300 * N * T ^ 3⌉₊ with w332491
  have hB1 : 300 * N * T ^ 3 ≤ (B : ℝ) := Nat.le_ceil _
  have w347809 : (B : ℝ) ≤ 300 * N * T ^ 3 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have w623408 : (2400 : ℝ) ≤ B := by
    calc (2400 : ℝ) = 300 * 8 * 1 := by norm_num
      _ ≤ 300 * N * T ^ 3 := by gcongr
      _ ≤ B := hB1
  refine ⟨w443466, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (by linarith : (2 : ℝ) ≤ B)
  · push_cast
    calc 2 * (B : ℝ) + 5 ≤ 2 * (300 * T ^ 5 * T ^ 3 + 1) + 5 := by
          have : 300 * N * T ^ 3 ≤ 300 * T ^ 5 * T ^ 3 := by gcongr
          linarith
      _ = 600 * T ^ 8 + 7 := by ring
      _ ≤ T ^ 2 * T ^ 8 := by
          have : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ w857782
          nlinarith
      _ = T ^ 10 := by ring
  · have : (j : ℝ) ≤ B := by
      calc (j : ℝ) ≤ T := w415066
        _ ≤ 300 * 8 * T := by linarith
        _ ≤ 300 * N * T ^ 3 := by
            have : T ≤ T ^ 3 := le_self_pow₀ w857782 (by norm_num)
            gcongr
        _ ≤ B := hB1
    have : j ≤ B := by exact_mod_cast this
    omega
  · have hx : 20 / (1 / (12 * T ^ 3)) * N / 4 = 60 * T ^ 3 * N := by
      rw [div_div_eq_mul_div, div_one]; ring
    rw [hx]
    calc 60 * T ^ 3 * N ≤ 60 * T ^ 3 * T ^ 5 := by gcongr
      _ = 60 * T ^ 8 := by ring
      _ ≤ T ^ 16 * T ^ 8 := by
          have : (100 : ℝ) ≤ T ^ 16 := hT.trans (le_self_pow₀ w857782 (by norm_num))
          have : (0 : ℝ) ≤ T ^ 8 := by positivity
          nlinarith
      _ = T ^ 24 := by ring
  · rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
    nlinarith


theorem w154249 {T : ℝ} {Y q n' : ℕ} (hT : 100 ≤ T) (w679150 : (q : ℝ) ≤ Real.exp T)
    (hY : 1 ≤ (Y : ℝ)) (w492727 : Real.log (2 * Y) ≤ T) (hn' : (n' : ℝ) ≤ T ^ 10) :
    Real.log ((max q (8 * (2 * Y) ^ n') * ⌈T ^ 24⌉₊ ^ 20 * ⌈T ^ 24⌉₊ ^ 40 : ℕ) : ℝ) ≤ T ^ 12 := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w404670 : (0 : ℝ) < T := by linarith
  have w865228 : T + 1 ≤ Real.exp T := Real.add_one_le_exp T
  have w194575 : 2 * (Y : ℝ) ≤ Real.exp T := (Real.log_le_iff_le_exp (by positivity)).mp w492727
  have hs : (⌈T ^ 24⌉₊ : ℝ) ≤ T ^ 25 := by
    have h1 : (⌈T ^ 24⌉₊ : ℝ) ≤ T ^ 24 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (1 : ℝ) ≤ T ^ 24 := one_le_pow₀ w857782
    calc (⌈T ^ 24⌉₊ : ℝ) ≤ T ^ 24 + 1 := h1
      _ ≤ T ^ 24 * 2 := by linarith
      _ ≤ T ^ 24 * T := by gcongr; linarith
      _ = T ^ 25 := by ring
  have w941848 : (⌈T ^ 24⌉₊ : ℝ) ≤ Real.exp (25 * T) := by
    calc (⌈T ^ 24⌉₊ : ℝ) ≤ T ^ 25 := hs
      _ ≤ Real.exp T ^ 25 := by gcongr; linarith
      _ = Real.exp (25 * T) := by rw [← Real.exp_nat_mul]; norm_num
  have hmax : max (q : ℝ) (8 * (2 * (Y : ℝ)) ^ n') ≤ Real.exp (T + T ^ 11) := by
    have w517172 : (n' : ℝ) * T ≤ T ^ 11 := by
      calc (n' : ℝ) * T ≤ T ^ 10 * T := by gcongr
        _ = T ^ 11 := by ring
    apply max_le
    · refine w679150.trans (Real.exp_le_exp.mpr ?_)
      have : (0 : ℝ) ≤ T ^ 11 := by positivity
      linarith
    · calc 8 * (2 * (Y : ℝ)) ^ n' ≤ Real.exp T * Real.exp T ^ n' := by
            gcongr; linarith
        _ = Real.exp (T + n' * T) := by rw [← Real.exp_nat_mul, ← Real.exp_add]
        _ ≤ Real.exp (T + T ^ 11) := by gcongr
  have hpos : (0 : ℝ) < ((max q (8 * (2 * Y) ^ n') * ⌈T ^ 24⌉₊ ^ 20 * ⌈T ^ 24⌉₊ ^ 40 : ℕ) : ℝ) := by
    have w722820 : 1 ≤ Y := by exact_mod_cast hY
    have hs0 : 0 < ⌈T ^ 24⌉₊ := Nat.ceil_pos.mpr (by positivity)
    have : 0 < max q (8 * (2 * Y) ^ n') * ⌈T ^ 24⌉₊ ^ 20 * ⌈T ^ 24⌉₊ ^ 40 :=
      Nat.mul_pos (Nat.mul_pos (lt_of_lt_of_le (Nat.mul_pos (by norm_num) (pow_pos (by omega) _))
        (le_max_right _ _)) (pow_pos hs0 _)) (pow_pos hs0 _)
    exact_mod_cast this
  rw [Real.log_le_iff_le_exp hpos]
  push_cast
  calc max (q : ℝ) (8 * (2 * (Y : ℝ)) ^ n') * (⌈T ^ 24⌉₊ : ℝ) ^ 20 * (⌈T ^ 24⌉₊ : ℝ) ^ 40
      ≤ Real.exp (T + T ^ 11) * Real.exp (25 * T) ^ 20 * Real.exp (25 * T) ^ 40 := by gcongr
    _ = Real.exp (T + T ^ 11 + 1500 * T) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    _ ≤ Real.exp (T ^ 12) := by
        apply Real.exp_le_exp.mpr
        have w754179 : (100 : ℝ) ≤ T ^ 10 := hT.trans (le_self_pow₀ w857782 (by norm_num))
        have w206190 : T ^ 11 = T ^ 10 * T := by ring
        have h12 : T ^ 12 = T * T ^ 11 := by ring
        have : 100 * T ≤ T ^ 11 := by rw [w206190]; nlinarith
        have : 100 * T ^ 11 ≤ T * T ^ 11 := by gcongr
        nlinarith


theorem w735426 {c C : ℕ} {T hi : ℝ} {N j : ℕ} (hC : 3000 * (c + 1) ^ 2 + 60000 ≤ C)
    (hT : 100 ≤ T) (hhi : 1 ≤ hi) (hN : (N : ℝ) ≤ T ^ 5) (w415066 : (j : ℝ) ≤ T) :
    (4 + 40 / (1 / (12 * T ^ 3))) * (N * (hi * (T ^ 24) ^ (c + 2)) * T ^ 12 * (T ^ 2) ^ c) + 40 * (T ^ 24) ^ 30 ≤
        (hi * (T ^ 24) ^ (c + 20)) ^ 3 ∧
      (4 + 40 / (1 / (12 * T ^ 3))) * (N * (hi * (T ^ 24) ^ (c + 2)) * T ^ 12 * (T ^ 2) ^ c) + 40 * (T ^ 24) ^ 30 ≤
        hi * T ^ C ∧
      (4 + 40 / (1 / (12 * T ^ 3))) * (10 * N / T ^ 24) + 40 / T ^ 24 ≤ 1 ∧
      (4 + 40 / (1 / (12 * T ^ 3))) * (10 * N / T ^ 24) + 40 / T ^ 24 + Real.sqrt (3 * j * (1 / (12 * T ^ 3))) ≤
        T⁻¹ := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w404670 : (0 : ℝ) < T := by linarith
  have hK : 4 + 40 / (1 / (12 * T ^ 3)) = 4 + 480 * T ^ 3 := by
    rw [div_div_eq_mul_div, div_one]; ring
  rw [hK]
  have w944431 : (10000 : ℝ) ≤ T ^ 2 := by nlinarith
  have w828013 : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ w857782
  have w438255 : 4 + 480 * T ^ 3 ≤ T ^ 5 := by
    have : 10000 * T ^ 3 ≤ T ^ 2 * T ^ 3 := by gcongr
    have h5 : T ^ 5 = T ^ 2 * T ^ 3 := by ring
    linarith
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set w : ℝ := (T ^ 24) ^ c with hw
  have hw1 : 1 ≤ w := one_le_pow₀ (one_le_pow₀ w857782)
  have w503105 : (T ^ 2) ^ c ≤ w := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ w857782 (by norm_num)) c
  have w009678 : (T ^ 24) ^ (c + 2) = w * T ^ 48 := by rw [hw, pow_add]; ring
  have w589096 : (T ^ 24) ^ (c + 20) = w * T ^ 480 := by rw [hw, pow_add]; ring
  have hH : (4 + 480 * T ^ 3) * (N * (hi * (T ^ 24) ^ (c + 2)) * T ^ 12 * (T ^ 2) ^ c) + 40 * (T ^ 24) ^ 30 ≤
      hi * (w ^ 2 * T ^ 722) := by
    rw [w009678]
    have h1 : (4 + 480 * T ^ 3) * (N * (hi * (w * T ^ 48)) * T ^ 12 * (T ^ 2) ^ c) ≤
        T ^ 5 * (T ^ 5 * (hi * (w * T ^ 48)) * T ^ 12 * w) := by gcongr
    have h3 : T ^ 5 * (T ^ 5 * (hi * (w * T ^ 48)) * T ^ 12 * w) = hi * (w ^ 2 * T ^ 70) := by ring
    have w911673 : (1 : ℝ) ≤ w ^ 2 := one_le_pow₀ hw1
    have h4 : hi * (w ^ 2 * T ^ 70) ≤ hi * (w ^ 2 * T ^ 720) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) (by positivity))
        (by linarith)
    set Z : ℝ := hi * (w ^ 2 * T ^ 720) with w512847
    have w081952 : 1 ≤ Z := by
      have : (1 : ℝ) ≤ T ^ 720 := one_le_pow₀ w857782
      calc (1 : ℝ) = 1 * (1 * 1) := by ring
        _ ≤ Z := by rw [w512847]; gcongr
    have h2 : 40 * (T ^ 24) ^ 30 ≤ Z * T := by
      have e1 : (T ^ 24) ^ 30 = T ^ 720 := by ring
      have e2 : Z * T = hi * w ^ 2 * T * T ^ 720 := by rw [w512847]; ring
      rw [e1, e2]
      gcongr
      calc (40 : ℝ) = 1 * 1 * 40 := by ring
        _ ≤ hi * w ^ 2 * T := by gcongr; linarith
    have h5 : hi * (w ^ 2 * T ^ 722) = Z * T * T := by rw [w512847]; ring
    rw [h5]
    have h7 : Z ≤ Z * T := le_mul_of_one_le_right (by linarith) w857782
    have w376869 : 2 * (Z * T) ≤ Z * T * T := by
      have : (0 : ℝ) ≤ Z * T := by positivity
      nlinarith
    linarith
  have w772902 : 48 * c + 722 ≤ C := by
    have : c ≤ (c + 1) ^ 2 := by nlinarith
    omega
  have w738511 : w ^ 2 * T ^ 722 = T ^ (48 * c + 722) := by rw [hw]; ring
  have hE : (4 + 480 * T ^ 3) * (10 * N / T ^ 24) + 40 / T ^ 24 ≤ 1 / (2 * T) := by
    have e1 : (4 + 480 * T ^ 3) * (10 * N / T ^ 24) + 40 / T ^ 24 = ((4 + 480 * T ^ 3) * (10 * N) + 40) / T ^ 24 := by
      field_simp
    rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (4 + 480 * T ^ 3) * (10 * N) ≤ T ^ 5 * (10 * T ^ 5) := by gcongr
    have w754179 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ w857782
    have h2 : ((4 + 480 * T ^ 3) * (10 * N) + 40) * (2 * T) ≤ 100 * T ^ 11 := by
      have e : T ^ 5 * (10 * T ^ 5) = 10 * T ^ 10 := by ring
      have e' : T ^ 11 = T ^ 10 * T := by ring
      rw [e'] ; nlinarith
    have h3 : 100 * T ^ 11 ≤ 1 * T ^ 24 := by
      have e : 1 * T ^ 24 = T ^ 13 * T ^ 11 := by ring
      rw [e]; gcongr; exact hT.trans (le_self_pow₀ w857782 (by norm_num))
    linarith
  have hsq : Real.sqrt (3 * j * (1 / (12 * T ^ 3))) ≤ 1 / (2 * T) := by
    rw [show (1 / (2 * T)) = Real.sqrt ((1 / (2 * T)) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    rw [div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have e : (12 * T ^ 3) = 12 * T * T ^ 2 := by ring
    rw [e]
    have : 3 * (j : ℝ) * (2 * T) ^ 2 = 12 * j * T ^ 2 := by ring
    rw [this]
    nlinarith
  have w117673 : 1 / (2 * T) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  refine ⟨?_, ?_, hE.trans w117673, ?_⟩
  · refine hH.trans ?_
    rw [w589096]
    have e : (hi * (w * T ^ 480)) ^ 3 = hi ^ 3 * (w ^ 3 * T ^ 1440) := by ring
    rw [e]
    have h1 : hi ≤ hi ^ 3 := le_self_pow₀ hhi (by norm_num)
    have h2 : w ^ 2 ≤ w ^ 3 := pow_le_pow_right₀ hw1 (by norm_num)
    have h3 : T ^ 722 ≤ T ^ 1440 := pow_le_pow_right₀ w857782 (by norm_num)
    gcongr
  · refine hH.trans ?_
    rw [w738511]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 w772902) (by linarith)
  · have : T⁻¹ = 1 / (2 * T) + 1 / (2 * T) := by field_simp; norm_num
    rw [this]
    linarith

end w883580.w452109
