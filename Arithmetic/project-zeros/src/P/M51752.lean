module
public import P.M98563

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w148757.w361931.w188135

theorem w538386 (k : ℕ) : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log two_pos]

theorem w013486 (k : ℕ) : (k : ℝ) + 1 ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    linarith

theorem w205747 {y b : ℝ} (hy : 0 ≤ y) (hyb : y ≤ Real.exp b) (k : ℕ) :
    y ^ k ≤ Real.exp (k * b) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hy hyb k

theorem v175911 {y b : ℝ} (hy : 0 < y) (h : Real.log y ≤ b) : y ≤ Real.exp b := by
  rw [← Real.exp_log hy]
  exact Real.exp_le_exp.mpr h

theorem w536597 {η s x : ℝ} (hs : 0 < s) (hsx : s ≤ x) (hx : 1 ≤ x) (hη : η ≤ x ^ (-(4 : ℝ))) :
    η ≤ s ^ (-3 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have h4 : x ^ (-(4 : ℝ)) = (x ^ (4 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h3 : s ^ (-3 : ℝ) = (s ^ (3 : ℕ))⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs.le, Real.rpow_natCast]
  rw [h3]
  refine hη.trans ?_
  rw [h4]
  apply inv_anti₀ (pow_pos hs 3)
  calc s ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hs.le hsx 3
    _ ≤ x ^ 4 := pow_le_pow_right₀ hx (by norm_num)

end w920300.v599355.w148757.w361931.w188135

namespace w920300.v599355.w148757.w361931

set_option maxHeartbeats 800000 in
open w188135 in
theorem w800469 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ w329369 : ℕ, ∀ w364621 : ℕ, w329369 ≤ w364621 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), w535905 C cp ϑ A₁ a x η n m L side →
    ∀ (w201609 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (w700772 w938284 w172159 w750103 : ℝ),
    w755983 C cp A₁ a x η n m side w201609 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ w700772 w938284 w172159 w750103 →
    ∀ (T h Y E ρ o ε U δ : ℝ), w071001 w364621 B x a n T h Y E ρ o ε U δ →
      (Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ side) ∧
      (η ≤ (side * Real.log 2) ^ (-3 : ℝ)) ∧
      (side ≤ eq' + 4 * n) ∧
      ((2 : ℝ) ^ eq' * 3 ^ r * (r + 1) * T ^ 10 ≤ 2 ^ side) ∧
      (Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ eq') ∧
      ((2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c) ≤ 2 ^ eq') ∧
      ((C / x ^ (-A₁)) ^ (2 * r) * T ^ c ≤ 2 ^ e₁) ∧
      (Y ^ n * (h * T) ^ c ≤ 2 ^ e₁) ∧
      (η ≤ (eq' * Real.log 2) ^ (-3 : ℝ)) := by
  intro C cp ϑ A₁ a c
  refine ⟨1, fun w364621 w351557 B => ?_⟩
  by_cases w370961 : 0 < ϑ
  swap
  · exact ⟨0, fun x _ η n m L side h0 => absurd h0.w879527 w370961⟩
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = (10 + 2 * c) * |B| + 2 * |C| * (2 * |A₁| + 2) + 1 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |Real.log C| + |A₁| + (3 + c) * |B| := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂⟩ := w624152 (D + 2 * K' + 4) ϑ w370961
  obtain ⟨x₃, hx₃⟩ := w560592 C cp ϑ A₁ a
  refine ⟨max x₂ x₃, fun x hx η n m L side h0 w201609 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ w700772 w938284 w172159 w750103 W
    T h Y E ρ o ε U δ hW => ?_⟩
  obtain ⟨w362824, hLK, -⟩ := hx₂ x (le_of_max_le_left hx)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hsx, hnx, w492960, w148024, -, -, -⟩ :=
    hx₃ x (le_of_max_le_right hx) η n m L side h0 w201609 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ w700772 w938284 w172159 w750103 W
  have hx1 : 1 ≤ x := h0.w050245
  have hx0 : 0 < x := by linarith
  have w821773 : 1 ≤ C := h0.w524779
  have hA₁ : 20 ≤ A₁ := h0.w042738
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have w833145 : 1 ≤ K' := by
    have : 0 ≤ (10 + 2 * (c : ℝ)) * |B| + 2 * |C| * (2 * |A₁| + 2) := by positivity
    linarith
  have w239942 : 1 ≤ Real.log x := by linarith
  have w308160 : 0 < Real.log x := by linarith
  have w203211 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have w588376 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have w716699 : 0 < Real.log 2 := by linarith
  have w435480 : 1 ≤ x ^ ϑ := Real.one_le_rpow hx1 w370961.le
  have hn : x ^ ϑ ≤ n := h0.w917391
  have hn1 : (1 : ℝ) ≤ n := w435480.trans hn
  have w379275 : K' * Real.log x ≤ n * Real.log 2 := by
    have w599581 : Real.log x ≤ Real.log x ^ 6 := by
      calc Real.log x = Real.log x ^ 1 := (pow_one _).symm
        _ ≤ Real.log x ^ 6 := pow_le_pow_right₀ w239942 (by norm_num)
    have h1 : K' * Real.log x ≤ K' * Real.log x ^ 6 := mul_le_mul_of_nonneg_left w599581 (by linarith)
    have h2 : 0 ≤ Real.log x ^ 6 := by positivity
    have h3 : (2 * K') * Real.log x ^ 6 ≤ (D + 2 * K' + 4) * Real.log x ^ 6 :=
      mul_le_mul_of_nonneg_right (by linarith) h2
    have h4 : (n : ℝ) * (1 / 2) ≤ n * Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have w722820 : 1 ≤ Y := hW.w005310
  have w597482 : 0 < Y := by linarith
  have w857782 : 1 ≤ T := (one_le_pow₀ hx1).trans hW.w487912
  have w404670 : 0 < T := by linarith
  have w420040 : 1 ≤ h := (one_le_pow₀ w857782).trans hW.w712866
  have w306346 : 1 ≤ h * T := one_le_mul_of_one_le_of_one_le w420040 w857782
  have w692140 : 0 ≤ Real.log Y := Real.log_nonneg w722820
  have w146394 : Real.log Y ≤ B * Real.log x := hW.w771002
  have w222776 : 0 ≤ B * Real.log x := w692140.trans w146394
  have hB : 0 ≤ B := (mul_nonneg_iff_of_pos_right w308160).mp w222776
  have w313564 : 0 ≤ Real.log (h * T) := Real.log_nonneg w306346
  have w872095 : (1 : ℝ) ≤ w364621 := by exact_mod_cast w351557
  have w461382 : Real.log (h * T) ≤ B * Real.log x := by
    have h1 := hW.w275477
    have h2 : 1 * Real.log (h * T) ≤ w364621 * Real.log (h * T) := mul_le_mul_of_nonneg_right w872095 w313564
    linarith
  have w154330 : Real.log T ≤ B * Real.log x := by
    have e : Real.log (h * T) = Real.log h + Real.log T := Real.log_mul (by linarith) (by linarith)
    have : 0 ≤ Real.log h := Real.log_nonneg w420040
    linarith
  have w356727 : Y ≤ Real.exp (B * Real.log x) := v175911 w597482 w146394
  have w526767 : h * T ≤ Real.exp (B * Real.log x) := v175911 (by linarith) w461382
  have w706548 : T ≤ Real.exp (B * Real.log x) := v175911 w404670 w154330
  have hKx : K' * Real.log x =
      (10 + 2 * c) * (B * Real.log x) + 2 * C * (2 * A₁ + 2) * Real.log x + Real.log x := by
    rw [hK', abs_of_nonneg hB, abs_of_nonneg (by linarith : (0 : ℝ) ≤ C),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ A₁)]
    ring
  have w052320 : 0 ≤ (c : ℝ) * (B * Real.log x) := mul_nonneg (Nat.cast_nonneg _) w222776
  have w326095 : 0 ≤ 2 * C * (2 * A₁ + 2) * Real.log x :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) w308160.le
  have w530166 : (w905775 C : ℝ) * n + 7 * n ≤ side := by
    have := w148024
    rw [add_mul] at this
    have : (0 : ℝ) ≤ side := Nat.cast_nonneg _
    linarith
  have w147508 : w905775 C * n + 7 * n ≤ side := by
    have : ((w905775 C * n + 7 * n : ℕ) : ℝ) ≤ side := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨P, hP⟩ : ∃ P, P = w905775 C * n := ⟨_, rfl⟩
  rw [← hP] at w147508
  have heq : eq' + 4 * n = side := by rw [W.eq_eq]; omega
  have he1 : e₁ + P = eq' := by rw [W.w138376, ← hP]; omega
  have w398946 : e₁ ≤ side := by omega
  have w360536 : e₁ ≤ eq' := by omega
  have heqR : (eq' : ℝ) + 4 * n = side := by exact_mod_cast heq
  have w552669 : (e₁ : ℝ) + w905775 C * n = eq' := by rw [hP] at he1; exact_mod_cast he1
  have w686584 : (side : ℝ) / 2 ≤ e₁ := by
    have := w148024
    rw [add_mul] at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  have w171732 : (n : ℝ) * Real.log x ^ 3 ≤ side := h0.w512054
  have hinner : Real.log C + A₁ * Real.log x + (3 + c) * (B * Real.log x) ≤ D * Real.log x := by
    have e1 : Real.log C ≤ |Real.log C| * Real.log x := by
      rw [abs_of_nonneg (Real.log_nonneg w821773)]
      exact le_mul_of_one_le_right (Real.log_nonneg w821773) w239942
    have e2 : A₁ * Real.log x ≤ |A₁| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self _) w308160.le
    have w694113 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self _) w308160.le
    have w033666 : (3 + (c : ℝ)) * (B * Real.log x) ≤ (3 + c) * (|B| * Real.log x) :=
      mul_le_mul_of_nonneg_left w694113 (by positivity)
    have w574061 : D * Real.log x = |Real.log C| * Real.log x + |A₁| * Real.log x + (3 + c) * (|B| * Real.log x) := by
      rw [hD]; ring
    linarith
  have w712107 : D ≤ Real.log x ^ 2 * (Real.log 2 / 2) := by
    have w745834 : D + 6 ≤ Real.log x := by linarith
    have hsq : (D + 6) * (D + 6) ≤ Real.log x ^ 2 := by
      rw [sq]; exact mul_le_mul w745834 w745834 (by linarith) (by linarith)
    have w674330 : (D + 6) * (D + 6) * Real.log 2 ≤ Real.log x ^ 2 * Real.log 2 :=
      mul_le_mul_of_nonneg_right hsq w716699.le
    have w399631 : (D + 6) * (D + 6) * 0.6931471803 ≤ (D + 6) * (D + 6) * Real.log 2 :=
      mul_le_mul_of_nonneg_left w203211.le (by positivity)
    have w514551 : 0 ≤ D * D := mul_self_nonneg D
    linarith
  have w184798 : D * Real.log x ≤ Real.log x ^ 3 * (Real.log 2 / 2) := by
    calc D * Real.log x ≤ Real.log x ^ 2 * (Real.log 2 / 2) * Real.log x :=
          mul_le_mul_of_nonneg_right w712107 w308160.le
      _ = Real.log x ^ 3 * (Real.log 2 / 2) := by ring
  have hM : n * (Real.log C + A₁ * Real.log x) + (3 * n + c) * (B * Real.log x) ≤ e₁ * Real.log 2 := by
    have w536415 : (c : ℝ) * (B * Real.log x) * 1 ≤ c * (B * Real.log x) * n :=
      mul_le_mul_of_nonneg_left hn1 w052320
    have h1 : (n : ℝ) * (Real.log C + A₁ * Real.log x + (3 + c) * (B * Real.log x)) ≤ n * (D * Real.log x) :=
      mul_le_mul_of_nonneg_left hinner (by linarith)
    have h2 : (n : ℝ) * (D * Real.log x) ≤ n * (Real.log x ^ 3 * (Real.log 2 / 2)) :=
      mul_le_mul_of_nonneg_left w184798 (by linarith)
    have h3 : (n : ℝ) * Real.log x ^ 3 * Real.log 2 ≤ side * Real.log 2 :=
      mul_le_mul_of_nonneg_right w171732 w716699.le
    have h4 : (side : ℝ) * Real.log 2 ≤ 2 * e₁ * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by linarith) w716699.le
    linarith
  have w430073 : 0 ≤ (n : ℝ) * (Real.log C + A₁ * Real.log x) :=
    mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (Real.log_nonneg w821773) (mul_nonneg (by linarith) w308160.le))
  have w995040 : 0 ≤ 3 * (n : ℝ) * (B * Real.log x) := mul_nonneg (by positivity) w222776
  have w498202 : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ e₁ := by
    rw [w538386]
    calc Y ^ (3 * n) * (h * T) ^ c
        ≤ Real.exp (((3 * n : ℕ) : ℝ) * (B * Real.log x)) * Real.exp ((c : ℝ) * (B * Real.log x)) :=
          mul_le_mul (w205747 w597482.le w356727 _) (w205747 (by linarith) w526767 _)
            (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((3 * n + c) * (B * Real.log x)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ Real.exp (e₁ * Real.log 2) := Real.exp_le_exp.mpr (by linarith)
  have hxA : 0 < x ^ A₁ := Real.rpow_pos_of_pos hx0 _
  have w966361 : C / x ^ (-A₁) = C * x ^ A₁ := by rw [Real.rpow_neg hx0.le, div_inv_eq_mul]
  have hw1 : 1 ≤ C * x ^ A₁ := by
    have : 1 ≤ x ^ A₁ := Real.one_le_rpow hx1 (by linarith)
    exact one_le_mul_of_one_le_of_one_le w821773 this
  have w595197 : Real.log (C * x ^ A₁) = Real.log C + A₁ * Real.log x := by
    rw [Real.log_mul (by linarith) hxA.ne', Real.log_rpow hx0]
  have hwe : C * x ^ A₁ ≤ Real.exp (Real.log C + A₁ * Real.log x) := by
    rw [← w595197, Real.exp_log (by linarith)]
  have hrn : 2 * r ≤ n := w492960
  have w753805 : r ≤ n := by omega
  have h7 : (C / x ^ (-A₁)) ^ (2 * r) * T ^ c ≤ 2 ^ e₁ := by
    rw [w966361, w538386]
    calc (C * x ^ A₁) ^ (2 * r) * T ^ c ≤ (C * x ^ A₁) ^ n * T ^ c :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw1 hrn) (by positivity)
      _ ≤ Real.exp (n * (Real.log C + A₁ * Real.log x)) * Real.exp (c * (B * Real.log x)) :=
          mul_le_mul (w205747 (by linarith) hwe _) (w205747 w404670.le w706548 _) (by positivity)
            (Real.exp_pos _).le
      _ = Real.exp (n * (Real.log C + A₁ * Real.log x) + c * (B * Real.log x)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (e₁ * Real.log 2) := Real.exp_le_exp.mpr (by linarith)
  have w957931 : T ^ 10 ≤ (2 : ℝ) ^ n := by
    rw [w538386]
    calc T ^ 10 ≤ Real.exp (((10 : ℕ) : ℝ) * (B * Real.log x)) := w205747 w404670.le w706548 10
      _ ≤ Real.exp (n * Real.log 2) := Real.exp_le_exp.mpr (by push_cast; linarith)
  have h4 : (2 : ℝ) ^ eq' * 3 ^ r * (r + 1) * T ^ 10 ≤ 2 ^ side := by
    have w911673 : (3 : ℝ) ^ r * (r + 1) ≤ 2 ^ (3 * n) := by
      calc (3 : ℝ) ^ r * (r + 1) ≤ 3 ^ r * 2 ^ r :=
            mul_le_mul_of_nonneg_left (w013486 r) (by positivity)
        _ = 6 ^ r := by rw [← mul_pow]; norm_num
        _ ≤ 6 ^ n := pow_le_pow_right₀ (by norm_num) w753805
        _ ≤ 8 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
        _ = 2 ^ (3 * n) := by rw [pow_mul]; norm_num
    have e : (2 : ℝ) ^ side = 2 ^ eq' * (2 ^ (3 * n) * 2 ^ n) := by
      rw [← heq, pow_add, ← pow_add]
      ring_nf
    rw [e]
    calc (2 : ℝ) ^ eq' * 3 ^ r * (r + 1) * T ^ 10 = 2 ^ eq' * ((3 ^ r * (r + 1)) * T ^ 10) := by ring
      _ ≤ 2 ^ eq' * (2 ^ (3 * n) * 2 ^ n) := by
          gcongr
  have w376090 : C ≤ 2 ^ (⌈Real.logb 2 C⌉₊) := by
    calc C = (2 : ℝ) ^ (Real.logb 2 C) := (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
      _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 C⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = 2 ^ (⌈Real.logb 2 C⌉₊) := Real.rpow_natCast _ _
  have ha : C ^ (2 * r) ≤ (2 : ℝ) ^ (⌈Real.logb 2 C⌉₊ * n) := by
    calc C ^ (2 * r) ≤ C ^ n := pow_le_pow_right₀ w821773 hrn
      _ ≤ (2 ^ ⌈Real.logb 2 C⌉₊) ^ n := pow_le_pow_left₀ (by linarith) w376090 n
      _ = 2 ^ (⌈Real.logb 2 C⌉₊ * n) := (pow_mul _ _ _).symm
  have hκ : (κ : ℝ) ≤ 2 * x ^ (2 * A₁) := by
    rw [W.w219194, w927159]
    have hz : (x ^ (-A₁))⁻¹ ^ 2 = x ^ (2 * A₁) := by
      rw [Real.rpow_neg hx0.le, inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      congr 1
      push_cast
      ring
    rw [hz]
    have h1 : 1 ≤ x ^ (2 * A₁) := Real.one_le_rpow hx1 (by linarith)
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x ^ (2 * A₁))
    linarith
  have hb : (((κ * r : ℕ) : ℝ)) ^ (2 * C) ≤ (2 : ℝ) ^ n := by
    rcases Nat.eq_zero_or_pos (κ * r) with hz | hpos
    · rw [hz, Nat.cast_zero, Real.zero_rpow (by linarith)]
      positivity
    · have w842435 : (0 : ℝ) < ((κ * r : ℕ) : ℝ) := by exact_mod_cast hpos
      have hrx : (r : ℝ) ≤ x := by
        have : (r : ℝ) ≤ n := by exact_mod_cast w753805
        linarith
      have hle : ((κ * r : ℕ) : ℝ) ≤ 2 * x ^ (2 * A₁)   * x := by
        push_cast
        exact mul_le_mul hκ hrx (Nat.cast_nonneg _) (by positivity)
      have w701380 : Real.log ((κ * r : ℕ) : ℝ) ≤ Real.log 2 + 2 * A₁ * Real.log x + Real.log x := by
        calc Real.log ((κ * r : ℕ) : ℝ) ≤ Real.log (2   * x ^ (2 * A₁) * x) := Real.log_le_log w842435 hle
          _ = Real.log 2 + 2 * A₁ * Real.log x + Real.log x := by
            rw [Real.log_mul (by positivity) hx0.ne',   Real.log_mul (by norm_num) (by positivity),
              Real.log_rpow hx0]
      have w740289 : Real.log 2 + 2 * A₁ * Real.log x + Real.log x ≤ (2 * A₁ + 2) * Real.log x := by
        linarith
      have w728137 : (Real.log 2 + 2 * A₁ * Real.log x + Real.log x) * (2 * C) ≤
          (2 * A₁ + 2) * Real.log x * (2 * C) :=
        mul_le_mul_of_nonneg_right w740289 (by linarith)
      rw [w538386, Real.rpow_def_of_pos w842435]
      apply Real.exp_le_exp.mpr
      have : Real.log ((κ * r : ℕ) : ℝ) * (2 * C) ≤ (Real.log 2 + 2 * A₁ * Real.log x + Real.log x) * (2 * C) :=
        mul_le_mul_of_nonneg_right w701380 (by linarith)
      linarith
  have hc : T ^ (2 * c) ≤ (2 : ℝ) ^ n := by
    rw [w538386]
    calc T ^ (2 * c) ≤ Real.exp (((2 * c : ℕ) : ℝ) * (B * Real.log x)) := w205747 w404670.le w706548 _
      _ ≤ Real.exp (n * Real.log 2) := Real.exp_le_exp.mpr (by push_cast; linarith)
  have w911673 : (2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c) ≤ 2 ^ eq' := by
    have e : (2 : ℝ) ^ eq' =
        2 ^ e₁ * 2 ^ (⌈Real.logb 2 C⌉₊ * n) * 2 ^ n * 2 ^ n * 2 ^ n := by
      rw [← he1, hP, w905775, pow_add]
      ring
    rw [e]
    calc (2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c)
        ≤ 2 ^ e₁ * 2 ^ (⌈Real.logb 2 C⌉₊ * n) * 2 ^ n * 2 ^ n := by
          gcongr 2 ^ e₁ * ?_ * ?_ * ?_
          all_goals first | exact ha | exact hb | exact hc
      _ ≤ 2 ^ e₁ * 2 ^ (⌈Real.logb 2 C⌉₊ * n) * 2 ^ n * 2 ^ n * 2 ^ n :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have w295514 : (0 : ℝ) < side := by
    have : (0 : ℝ) < n * Real.log x ^ 3 := by positivity
    linarith
  have w979414 : (0 : ℝ) < eq' := by
    have : (0 : ℝ) < e₁ := by linarith
    have : (e₁ : ℝ) ≤ eq' := by exact_mod_cast w360536
    linarith
  have w758529 : (eq' : ℝ) ≤ side := by exact_mod_cast (by omega : eq' ≤ side)
  have hη : η ≤ x ^ (-(4 : ℝ)) := h0.w551512
  have w387727 : η ≤ (side * Real.log 2) ^ (-3 : ℝ) := by
    apply w536597 (by positivity) _ hx1 hη
    have : (side : ℝ) * Real.log 2 ≤ side := mul_le_of_le_one_right w295514.le (by linarith)
    linarith
  have w527486 : η ≤ (eq' * Real.log 2) ^ (-3 : ℝ) := by
    apply w536597 (by positivity) _ hx1 hη
    have : (eq' : ℝ) * Real.log 2 ≤ eq' := mul_le_of_le_one_right w979414.le (by linarith)
    linarith
  refine ⟨w498202.trans (pow_le_pow_right₀ (by norm_num) w398946), w387727, by omega, h4,
    w498202.trans (pow_le_pow_right₀ (by norm_num) w360536), w911673, h7, ?_, w527486⟩
  calc Y ^ n * (h * T) ^ c ≤ Y ^ (3 * n) * (h * T) ^ c :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w722820 (by omega)) (by positivity)
    _ ≤ 2 ^ e₁ := w498202

end w920300.v599355.w148757.w361931
