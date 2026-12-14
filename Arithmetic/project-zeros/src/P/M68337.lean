module
public import P.M84578
public import P.M98563

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w148757.w361931

theorem w701171 {a b n : ℕ} {T : ℝ} (hab : a + n ≤ b) (hT : T ^ 10 ≤ (2 : ℝ) ^ n) :
    (2 : ℝ) ^ a * T ^ 10 ≤ 2 ^ b := by
  calc (2 : ℝ) ^ a * T ^ 10 ≤ 2 ^ a * 2 ^ n := by gcongr
    _ = 2 ^ (a + n) := (pow_add _ _ _).symm
    _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab

theorem w464493 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ w329369 : ℕ, ∀ w364621 : ℕ, w329369 ≤ w364621 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), w535905 C cp ϑ A₁ a x η n m L side →
    ∀ (w201609 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (w700772 w938284 w172159 w750103 : ℝ),
    w755983 C cp A₁ a x η n m side w201609 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ w700772 w938284 w172159 w750103 →
    ∀ (T h Y E ρ o ε U δ : ℝ), w071001 w364621 B x a n T h Y E ρ o ε U δ →
      ((2 : ℝ) ^ e₁ * T ^ 10 ≤ 2 ^ eq') ∧
      ((2 : ℝ) ^ eq₂ * T ^ 10 ≤ 2 ^ eq') ∧
      ((2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ e₁) ∧
      ((2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ eq₂) ∧
      ((2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ e₁') ∧
      (Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ e₃) ∧
      (eq' ≤ eq₂ + n) ∧
      ((2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ eq₂) ∧
      (Y ^ n * (h * T) ^ c ≤ 2 ^ e₃) := by
  intro C cp ϑ A₁ a c
  refine ⟨c + 10, fun w364621 w351557 B => ?_⟩
  by_cases w370961 : 0 < ϑ
  swap
  · exact ⟨0, fun x _ η n m L side h0 => absurd h0.w879527 w370961⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 20 * (|B| + (w905775 C : ℝ) + 10) := ⟨_, rfl⟩
  obtain ⟨x₀, hx₀⟩ := w624152 K ϑ w370961
  refine ⟨x₀, fun x hx η n m L side h0 w201609 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ w700772 w938284 w172159 w750103 hw
    T h Y E ρ o ε U δ hW => ?_⟩
  obtain ⟨w292120, w053812, -⟩ := hx₀ x hx
  have hB0 : 0 ≤ |B| := abs_nonneg B
  have w159711 : (0 : ℝ) ≤ w905775 C := Nat.cast_nonneg _
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ e₃ := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ side := Nat.cast_nonneg _
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  have w239942 : 1 ≤ Real.log x := le_trans hK1 w053812
  have hx1 : 1 ≤ x := h0.w050245
  have w599581 : Real.log x ≤ Real.log x ^ 6 := le_self_pow₀ w239942 (by norm_num)
  have w491648 : Real.log x ≤ Real.log x ^ 3 := le_self_pow₀ w239942 (by norm_num)
  have hn_ge : K * Real.log x ^ 6 ≤ n := le_trans w292120 h0.w917391
  have w103355 : K * Real.log x ≤ n :=
    le_trans (mul_le_mul_of_nonneg_left w599581 (by linarith)) hn_ge
  have w448479 : 20 * (|B| * Real.log x) ≤ K * Real.log x := by
    rw [hK]; nlinarith
  have hn1 : (1 : ℝ) ≤ n := by nlinarith
  have w857782 : 1 ≤ T := le_trans (one_le_pow₀ hx1) hW.w487912
  have w420040 : 1 ≤ h := le_trans (one_le_pow₀ w857782) hW.w712866
  have w404670 : 0 < T := by linarith
  have w306346 : 1 ≤ h * T := by nlinarith
  have w633068 : 0 < h * T := by linarith
  have w311977 : 0 ≤ Real.log (h * T) := Real.log_nonneg w306346
  have w180663 : Real.log T ≤ Real.log (h * T) := Real.log_le_log w404670 (by nlinarith)
  have w872095 : (c : ℝ) + 10 ≤ w364621 := by exact_mod_cast w351557
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hβ : (w364621 : ℝ) * Real.log (h * T) ≤ B * Real.log x := hW.w275477
  have w222776 : B * Real.log x ≤ |B| * Real.log x :=
    mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith)
  have w203211 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have w754179 : (10 : ℝ) * Real.log (h * T) ≤ w364621 * Real.log (h * T) :=
    mul_le_mul_of_nonneg_right (by linarith) w311977
  have hcc : (c : ℝ) * Real.log (h * T) ≤ w364621 * Real.log (h * T) :=
    mul_le_mul_of_nonneg_right (by linarith) w311977
  have hn2 : (n : ℝ) / 2 ≤ n * Real.log 2 := by nlinarith
  have w957931 : T ^ 10 ≤ (2 : ℝ) ^ n := by
    rw [← Real.log_le_log_iff (pow_pos w404670 _) (pow_pos two_pos _), Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have w148024 : 3 ≤ w905775 C := by show 3 ≤ ⌈Real.logb 2 C⌉₊ + 3; omega
  have w379649 : (w905775 C : ℝ) + 6 ≤ Real.log x ^ 3 / 2 := by rw [hK] at w053812; linarith
  have w688553 : ((w905775 C : ℝ) + 6) * n ≤ side / 2 := by
    have := mul_le_mul_of_nonneg_right w379649 w143865
    have hs := h0.w512054
    linarith
  have w237598 : w905775 C * n + 6 * n ≤ side := by
    have : ((w905775 C * n + 6 * n : ℕ) : ℝ) ≤ side := by push_cast; linarith
    exact_mod_cast this
  have hnp : n ≤ w905775 C * n := Nat.le_mul_of_pos_left n (by omega)
  have key : e₁ + n ≤ eq' ∧ eq₂ + n ≤ eq' ∧ e₁' + n ≤ e₁ ∧ e₁' + n ≤ eq₂ ∧ e₃ + n ≤ e₁' ∧
      eq' ≤ eq₂ + n ∧ e₃ + n ≤ eq₂ ∧ e₃ + 6 * n + w905775 C * n = side := by
    have h1 := hw.eq_eq
    have h2 := hw.w138376
    have h3 := hw.w780560
    have h4 := hw.w337322
    have h5 := hw.w234979
    generalize w905775 C * n = p at h2 w237598 hnp ⊢
    omega
  obtain ⟨w456038, w475049, w303567, w824431, w353047, w629055, w839076, w670006⟩ := key
  have w567686 : (n : ℝ) * Real.log x ^ 3 / 2 ≤ e₃ := by
    have w376869 : ((e₃ + 6 * n + w905775 C * n : ℕ) : ℝ) = side := by rw [w670006]
    push_cast at w376869
    have hs := h0.w512054
    linarith
  have w722820 : 1 ≤ Y := hW.w005310
  have w597482 : 0 < Y := by linarith
  have w292837 : 0 ≤ Real.log Y := Real.log_nonneg w722820
  have w108215 : Real.log Y ≤ |B| * Real.log x := le_trans hW.w771002 w222776
  have w911673 : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ e₃ := by
    rw [← Real.log_le_log_iff (mul_pos (pow_pos w597482 _) (pow_pos w633068 _)) (pow_pos two_pos _),
      Real.log_mul (pow_pos w597482 _).ne' (pow_pos w633068 _).ne', Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    have a1 : 20 * |B| ≤ Real.log x := by rw [hK] at w053812; linarith
    have a2 : 20 * |B| * Real.log x ≤ Real.log x * Real.log x :=
      mul_le_mul_of_nonneg_right a1 (by linarith)
    have a3 : Real.log x * Real.log x ≤ Real.log x ^ 3 := by nlinarith
    have w759333 : 0 ≤ |B| * Real.log x := mul_nonneg hB0 (by linarith)
    have w963677 : 16 * |B| * Real.log x ≤ Real.log x ^ 3 := by linarith
    have w560602 : 16 * |B| * Real.log x * n ≤ Real.log x ^ 3 * n :=
      mul_le_mul_of_nonneg_right w963677 w143865
    have w531508 : (e₃ : ℝ) * (1 / 2) ≤ e₃ * Real.log 2 := mul_le_mul_of_nonneg_left w203211.le he0
    have w142267 : 1 * (|B| * Real.log x) ≤ n * (|B| * Real.log x) :=
      mul_le_mul_of_nonneg_right hn1 w759333
    have a7 : 3 * n * Real.log Y ≤ 3 * n * (|B| * Real.log x) :=
      mul_le_mul_of_nonneg_left w108215 (by linarith)
    linarith
  have w004267 : Y ^ n * (h * T) ^ c ≤ 2 ^ e₃ := by
    refine le_trans ?_ w911673
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w722820 (by omega)) (pow_nonneg w633068.le _)
  exact ⟨w701171 w456038 w957931, w701171 w475049 w957931, w701171 w303567 w957931,
    w701171 w824431 w957931, w701171 w353047 w957931, w911673, w629055,
    w701171 w839076 w957931, w004267⟩

end w920300.v599355.w148757.w361931
