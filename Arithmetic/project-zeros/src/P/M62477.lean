module

public import P.M71816

@[expose] public section

noncomputable section

open Filter Real w920300.v493898.w411873.w550850

namespace w920300.v493898.w411873.w315416

theorem v728609 (A aQ c₀ x : ℝ) (d n K : ℕ) (hA : 0 ≤ A) (hx : 1 ≤ x) (hn1 : 1 ≤ n)
    (hn : (n : ℝ) ≤ x ^ (0.9 : ℝ)) (hK : (K : ℝ) ≤ x ^ aQ)
    (hC : (2 ^ 23 * 51 * d : ℝ) ≤ x ^ (c₀ - (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)))) :
    ((K * (50 * n + 1) * 2 ^ (⌈(2 * A + 7) * logb 2 x⌉₊ + 10) * d : ℕ) : ℝ) *
      2 ^ (⌈(2 * A + 7) * logb 2 x⌉₊ + 10 + 1) ≤ x ^ c₀ := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hG := w083259 (2 * A + 7) x (by linarith) hx
  set g := ⌈(2 * A + 7) * logb 2 x⌉₊ + 10 with hg
  have hn' : (50 * (n : ℝ) + 1) ≤ 51 * x ^ (0.9 : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have p1 : 0 ≤ x ^ aQ := rpow_nonneg hx0.le _
  have p2 : 0 ≤ x ^ (0.9 : ℝ) := rpow_nonneg hx0.le _
  have w042049 : 0 ≤ x ^ (2 * A + 7) := rpow_nonneg hx0.le _
  have w087246 : (0 : ℝ) ≤ 2 ^ g := by positivity
  have s1 : (K : ℝ) * (50 * n + 1) ≤ x ^ aQ * (51 * x ^ (0.9 : ℝ)) :=
    mul_le_mul hK hn' (by positivity) p1
  have s2 : (K : ℝ) * (50 * n + 1) * 2 ^ g ≤ x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) :=
    mul_le_mul s1 hG w087246 (mul_nonneg p1 (by positivity))
  have w624511 : (K : ℝ) * (50 * n + 1) * 2 ^ g * d ≤
      x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) * d :=
    mul_le_mul_of_nonneg_right s2 (by positivity)
  have w886459 : (K : ℝ) * (50 * n + 1) * 2 ^ g * d * (2 * 2 ^ g) ≤
      x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) * d * (2 * (2 ^ 11 * x ^ (2 * A + 7))) :=
    mul_le_mul w624511 (by linarith) (by positivity)
      (mul_nonneg (mul_nonneg (mul_nonneg p1 (by positivity)) (by positivity)) (by positivity))
  have e : x ^ aQ * x ^ (0.9 : ℝ) * x ^ (2 * A + 7) * x ^ (2 * A + 7) =
      x ^ (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)) := by
    rw [rpow_add hx0 (aQ + 0.9 + (2 * A + 7)), rpow_add hx0 (aQ + 0.9), rpow_add hx0 aQ]
  have w855738 : 0 ≤ x ^ (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)) := rpow_nonneg hx0.le _
  push_cast
  calc (K : ℝ) * (50 * n + 1) * 2 ^ g * d * 2 ^ (g + 1)
      = (K : ℝ) * (50 * n + 1) * 2 ^ g * d * (2 * 2 ^ g) := by ring
    _ ≤ x ^ aQ * (51 * x ^ (0.9 : ℝ)) * (2 ^ 11 * x ^ (2 * A + 7)) * d *
        (2 * (2 ^ 11 * x ^ (2 * A + 7))) := w886459
    _ = (2 ^ 23 * 51 * d) * (x ^ aQ * x ^ (0.9 : ℝ) * x ^ (2 * A + 7) * x ^ (2 * A + 7)) := by ring
    _ ≤ x ^ (c₀ - (aQ + 0.9 + (2 * A + 7) + (2 * A + 7))) *
        x ^ (aQ + 0.9 + (2 * A + 7) + (2 * A + 7)) := by
      rw [e]; exact mul_le_mul_of_nonneg_right hC w855738
    _ = x ^ c₀ := by rw [← rpow_add hx0, sub_add_cancel]

theorem v343441 (A c₀ w056596 x lq : ℝ) (n : ℕ) (hA : 0 ≤ A) (hc : 0 ≤ c₀) (hx : 1 ≤ x) (hn1 : 1 ≤ n)
    (hn : (n : ℝ) ≤ x ^ (0.9 : ℝ)) (hlq : lq ≤ 2 * x ^ 2)
    (w540136 : 40 * ((2 * A + 7) / log 2) * c₀ * log x ^ 2 +
      (2 * ((2 * A + 7) / log 2) * log 2 + 500 * c₀) * log x + 24 * log 2 ≤ log x ^ 3)
    (w643367 : 1 * log x ^ 3 ≤ x) (w619423 : 100 * log (max w056596 4) + 4 ≤ x) :
    lq + (2 * ((⌈(2 * A + 7) * logb 2 x⌉₊ + 10 : ℕ) : ℝ) * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
        2 * log (⌈max w056596 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ)) ≤ x ^ 3 ∧
      2 * ((⌈(2 * A + 7) * logb 2 x⌉₊ + 10 : ℕ) : ℝ) * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
          2 * log (⌈max w056596 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
        (100 * log (max w056596 4) + 1) * n + log x ^ 3 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hL : 0 ≤ log x := log_nonneg hx
  have w627551 : (4 : ℝ) ≤ max w056596 4 := le_max_right _ _
  have w104236 : 0 < log (max w056596 4) := log_pos (by linarith)
  have hS : 1 ≤ x ^ c₀ := one_le_rpow hx hc
  have hy1 : 1 ≤ (x ^ c₀) ^ 20 := one_le_pow₀ hS
  have w509288 : 1 ≤ max w056596 4 ^ (50 * n) := one_le_pow₀ (by linarith)
  have hy2 : 1 ≤ max w056596 4 ^ (50 * n) * (x ^ c₀) ^ 30 :=
    one_le_mul_of_one_le_of_one_le w509288 (one_le_pow₀ hS)
  have w857782 : log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) ≤ log 2 + 20 * c₀ * log x := by
    have := w860125 _ hy1
    rw [Real.log_pow, log_rpow hx0] at this
    push_cast at this
    linarith
  have w552901 := w800440 _ hy1
  have w944431 : log (⌈max w056596 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
      log 2 + 50 * n * log (max w056596 4) + 30 * c₀ * log x := by
    have := w860125 _ hy2
    rw [log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, log_rpow hx0] at this
    push_cast at this
    linarith
  have hg := w106399 (2 * A + 7) x (by linarith) hx
  set u := (2 * A + 7) / log 2 with hu
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (log_nonneg one_le_two)
  set g : ℝ := ((⌈(2 * A + 7) * logb 2 x⌉₊ + 10 : ℕ) : ℝ) with w799495
  have prod : g * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) ≤ (u * log x + 11) * (log 2 + 20 * c₀ * log x) :=
    mul_le_mul hg w857782 w552901 (by positivity)
  have expand : 2 * ((u * log x + 11) * (log 2 + 20 * c₀ * log x)) =
      40 * u * c₀ * log x ^ 2 + (2 * u * log 2 + 440 * c₀) * log x + 22 * log 2 := by ring
  have w258206 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsum : 2 * g * log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) +
      2 * log (⌈max w056596 4 ^ (50 * n) * (x ^ c₀) ^ 30⌉₊ : ℝ) ≤
      (100 * log (max w056596 4) + 1) * n + log x ^ 3 := by
    nlinarith
  refine ⟨?_, hsum⟩
  have w817533 : x ^ (0.9 : ℝ) ≤ x := by
    have := rpow_le_rpow_of_exponent_le hx (show (0.9 : ℝ) ≤ 1 by norm_num)
    rwa [rpow_one] at this
  have hnx : (100 * log (max w056596 4) + 1) * n ≤ (100 * log (max w056596 4) + 1) * x :=
    mul_le_mul_of_nonneg_left (le_trans hn w817533) (by linarith)
  have hx2 : (100 * log (max w056596 4) + 2) * x ≤ (100 * log (max w056596 4) + 2) * x ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have hx3 : (100 * log (max w056596 4) + 4) * x ^ 2 ≤ x * x ^ 2 :=
    mul_le_mul_of_nonneg_right w619423 (by positivity)
  have w694113 : x * x ^ 2 = x ^ 3 := by ring
  linarith

theorem w367014 (B c₀ x w325677 : ℝ) (k : ℕ) (hx : 2 ≤ x) (w396579 : w325677 ≤ B * log x) (hk : (k : ℝ) ≤ x + 1)
    (hB : 4 * |B| * log x ≤ x) (hc : 160 * c₀ * log x ≤ x) :
    k * w325677 + 80 * c₀ * log x ≤ x ^ 2 := by
  have hL : 0 ≤ log x := log_nonneg (by linarith)
  have w532320 : (0 : ℝ) ≤ k := by positivity
  have h1 : w325677 ≤ |B| * log x := le_trans w396579 (mul_le_mul_of_nonneg_right (le_abs_self B) hL)
  have w482950 : 0 ≤ |B| * log x := mul_nonneg (abs_nonneg B) hL
  have h2 : (k : ℝ) * w325677 ≤ k * (|B| * log x) := mul_le_mul_of_nonneg_left h1 w532320
  have h3 : (k : ℝ) * (|B| * log x) ≤ (x + 1) * (|B| * log x) := mul_le_mul_of_nonneg_right hk w482950
  have h4 : (x + 1) * (4 * |B| * log x) ≤ (x + 1) * x := mul_le_mul_of_nonneg_left hB (by linarith)
  nlinarith

theorem w042350 (B c₀ x w168457 : ℝ) (hx : 1 ≤ x) (hlh : w168457 ≤ B * log x)
    (h : (2 * |B| + 100 * c₀) * log x ≤ x ^ c₀) : 2 * w168457 + 100 * c₀ * log x ≤ x ^ c₀ := by
  have hL : 0 ≤ log x := log_nonneg hx
  have h1 : w168457 ≤ |B| * log x := le_trans hlh (mul_le_mul_of_nonneg_right (le_abs_self B) hL)
  nlinarith

theorem w723314 (B x w325677 w168457 w864910 : ℝ) (w430135 w175595 k : ℕ) (hx : 2 ≤ x) (w396579 : w325677 ≤ B * log x)
    (hlh : w168457 ≤ B * log x) (w180663 : w864910 ≤ B * log x) (hk : (k : ℝ) ≤ x + 1)
    (hB : 4 * |B| * log x ≤ x) (w513829 : 2 * ((w175595 : ℝ) * ((w430135 : ℝ) + 2)) * |B| * log x ≤ x) :
    k * w325677 + w175595 * (w168457 + (w430135 + 1) * w864910) ≤ x ^ 2 := by
  have hL : 0 ≤ log x := log_nonneg (by linarith)
  have w532320 : (0 : ℝ) ≤ k := by positivity
  have w632629 : (0 : ℝ) ≤ w175595 := by positivity
  have w307765 : (0 : ℝ) ≤ (w430135 : ℝ) + 1 := by positivity
  have w482950 : 0 ≤ |B| * log x := mul_nonneg (abs_nonneg B) hL
  have up : ∀ y : ℝ, y ≤ B * log x → y ≤ |B| * log x := fun y hy =>
    le_trans hy (mul_le_mul_of_nonneg_right (le_abs_self B) hL)
  have h2 : (k : ℝ) * w325677 ≤ k * (|B| * log x) := mul_le_mul_of_nonneg_left (up _ w396579) w532320
  have h3 : (k : ℝ) * (|B| * log x) ≤ (x + 1) * (|B| * log x) := mul_le_mul_of_nonneg_right hk w482950
  have h4 : (x + 1) * (4 * |B| * log x) ≤ (x + 1) * x := mul_le_mul_of_nonneg_left hB (by linarith)
  have h5 : w168457 + (w430135 + 1) * w864910 ≤ |B| * log x + (w430135 + 1) * (|B| * log x) :=
    add_le_add (up _ hlh) (mul_le_mul_of_nonneg_left (up _ w180663) w307765)
  have w911673 : (w175595 : ℝ) * (w168457 + (w430135 + 1) * w864910) ≤ w175595 * (|B| * log x + (w430135 + 1) * (|B| * log x)) :=
    mul_le_mul_of_nonneg_left h5 w632629
  nlinarith

end w920300.v493898.w411873.w315416
