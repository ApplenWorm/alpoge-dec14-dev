module
public import P.M52190
public import P.M79081
public import P.M10694
public import P.M92776
public import P.M66152
public import P.M10090

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961

set_option maxHeartbeats 800000 in
theorem w737144 (c c' w879939 cH : ℕ) (hc : 1 ≤ c) :
    ∃ D : ℝ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∃ P : w752184 c c' w879939 cH m, P.ℓ ≤ D * Real.log m := by
  obtain ⟨a, ha⟩ : ∃ n : ℕ, n = c + c' + 3 := ⟨_, rfl⟩
  obtain ⟨w067630, w108647⟩ : ∃ n : ℕ, n = 2 * a + 6 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ n : ℕ, n = c' + w879939 + 1 := ⟨_, rfl⟩
  obtain ⟨w482318, w117570⟩ : ∃ n : ℕ, n = 4 * (A + 1) + A * cH + c' * w879939 + c' + w879939 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ n : ℕ, n = (w482318 + A) * (c' + w879939 + cH) := ⟨_, rfl⟩
  obtain ⟨w269095, hBg⟩ : ∃ n : ℕ, n = W + w482318 + c + c' + 5 := ⟨_, rfl⟩
  obtain ⟨Z, w512847⟩ : ∃ n : ℕ, n = A * cH + A := ⟨_, rfl⟩
  obtain ⟨w720778, w434634⟩ : ∃ n : ℕ, n = (w269095 + A) * 20 + Z + 1 := ⟨_, rfl⟩
  obtain ⟨w610521, w463283⟩ : ∃ n : ℕ, n = w720778 + 1 + W := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ n : ℕ, n = w067630 * w610521 := ⟨_, rfl⟩
  obtain ⟨b, w700477⟩ : ∃ n : ℕ, n = w067630 * W := ⟨_, rfl⟩
  obtain ⟨w548221, hKC⟩ : ∃ n : ℕ, n = 4 * M + b + 4 := ⟨_, rfl⟩
  obtain ⟨w962158, w547519⟩ : ∃ n : ℕ, n = w067630 * (w720778 + 1) + w548221 * (a + 1) + M + b + a + 3 := ⟨_, rfl⟩
  have w537358 : (w482318 + 1) * c' ≤ W := by rw [hW]; exact Nat.mul_le_mul (by omega) (by omega)
  have w390048 : (w482318 + 1) * w879939 ≤ W := by rw [hW]; exact Nat.mul_le_mul (by omega) (by omega)
  have w785563 : (w482318 + A) * cH ≤ W := by rw [hW]; exact Nat.mul_le_mul (by omega) (by omega)
  have w050586 : w067630 ≤ w962158 := le_trans (Nat.le_mul_of_pos_right w067630 (by omega : 0 < w720778 + 1)) (by omega)
  have hA1 : 1 ≤ A := by omega
  obtain ⟨x₀, hx₀⟩ := w925625
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 ((w249988 (w962158 : ℝ) c).and
    (Filter.eventually_ge_atTop (⌈x₀⌉₊ + 8 * c + c' + 200)))
  refine ⟨w962158, m₀, fun m hm => ?_⟩
  obtain ⟨hlc, hmN⟩ := hm₀ m hm
  have w551070 : (200 : ℝ) ≤ m := by exact_mod_cast (by omega : 200 ≤ m)
  have w960908 : x₀ ≤ m := (Nat.le_ceil x₀).trans (by exact_mod_cast (by omega : ⌈x₀⌉₊ ≤ m))
  have w851464 : 8 * (c : ℝ) ≤ m := by exact_mod_cast (by omega : 8 * c ≤ m)
  have w186593 : c' ≤ m := by omega
  have hu1 : (1 : ℝ) ≤ m := by linarith
  have hu0 : (0 : ℝ) < m := by linarith
  have w589757 : ∀ n : ℕ, (1 : ℝ) ≤ (m : ℝ) ^ n := fun n => one_le_pow₀ hu1
  have w075072 : ∀ n : ℕ, (0 : ℝ) < (m : ℝ) ^ n := fun n => pow_pos hu0 n
  have w324163 : ∀ i j : ℕ, i ≤ j → (m : ℝ) ^ i ≤ (m : ℝ) ^ j := fun i j h => pow_le_pow_right₀ hu1 h
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (m : ℝ) ^ w067630 := ⟨_, rfl⟩
  have w857782 : 1 ≤ T := by rw [hT]; exact w589757 w067630
  have w404670 : 0 < T := by linarith
  have w438916 : ∀ i j : ℕ, i ≤ j → T ^ i ≤ T ^ j := fun i j h => pow_le_pow_right₀ w857782 h
  have w735590 : ∀ n : ℕ, 0 < T ^ n := fun n => pow_pos w404670 n
  have w984735 : ∀ n : ℕ, 1 ≤ T ^ n := fun n => one_le_pow₀ w857782
  have w070823 : ∀ n : ℕ, n ≤ w067630 → (m : ℝ) ^ n ≤ T := fun n h => by rw [hT]; exact w324163 n w067630 h
  have w304552 : (m : ℝ) * m = (m : ℝ) ^ 2 := by ring
  have w989954 : (m : ℝ) ≤ T := by simpa using w070823 1 (by omega)
  have w802001 : 200 ≤ T := by linarith
  have w564373 : (m : ℝ) ^ 2 ≤ T := w070823 2 (by omega)
  have w092051 : (m : ℝ) ^ 3 ≤ T := w070823 3 (by omega)
  have w978585 : 2 * (m : ℝ) ≤ T := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ m) hu0.le
    linarith
  have w479972 : ∀ n : ℕ, 1 ≤ n → T ≤ T ^ n := fun n h => by simpa using w438916 1 n h
  obtain ⟨q, hqp, w094685, w423175⟩ := Nat.exists_prime_lt_and_le_two_mul (m ^ a) (pow_ne_zero _ (by omega))
  have w651868 : (m : ℝ) ^ a < q := by exact_mod_cast w094685
  have w801041 : (q : ℝ) ≤ 2 * (m : ℝ) ^ a := by exact_mod_cast w423175
  have w190203 : (0 : ℝ) < q := lt_trans (w075072 a) w651868
  have hua : (m : ℝ) ≤ (m : ℝ) ^ a := by simpa using w324163 1 a (by omega)
  have w396826 : (m : ℝ) ≤ q := hua.trans w651868.le
  have w067539 : (q : ℝ) ≤ (m : ℝ) ^ (a + 1) := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ m) (w075072 a).le
    rw [pow_succ]; linarith
  have w679150 : (q : ℝ) ≤ T := w067539.trans (w070823 _ (by omega))
  have w154189 : (1 : ℝ) ≤ q := by linarith
  have w890949 : ∀ i j : ℕ, i ≤ j → (q : ℝ) ^ i ≤ (q : ℝ) ^ j := fun i j h => pow_le_pow_right₀ w154189 h
  have hq3 : Real.exp 1 ≤ q := by have := Real.exp_one_lt_d9; linarith
  have w563214 : 0 ≤ Real.log q := Real.log_nonneg w154189
  have w671071 : Real.log q ≤ ((a + 1 : ℕ) : ℝ) * Real.log m := by
    have := Real.log_le_log w190203 w067539
    rwa [Real.log_pow] at this
  have w225177 : 1 ≤ Real.log m := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  obtain ⟨η, L, K, w458178, w103363, w886686, w052094, w012822, w142431, w642288, w978798, hKL, htop, w675054, w040200⟩ :=
    w919494 c c' a (by omega) (by omega) w551070 w978585 w651868 w801041
  have w076856 : 0 < Real.exp (L * η) := Real.exp_pos _
  have w214820 : Real.exp (L * η) ≤ q := by
    have h1 : (1 : ℝ) - 1 / T ≤ 1 := by have : 0 < 1 / T := one_div_pos.2 w404670; linarith
    have := mul_le_mul_of_nonneg_left h1 w190203.le
    linarith
  have w460386 : Real.exp (L * η) ≤ T := w214820.trans w679150
  have w355290 : (K : ℝ) ≤ T := w040200.trans (w070823 _ (by omega))
  have w731737 : Real.exp (K * η) ≤ T := w675054.trans (w070823 _ (by omega))
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = (w962158 : ℝ) * Real.log m := ⟨_, rfl⟩
  have w515152 : ∀ N : ℕ, N ≤ w962158 → (N : ℝ) * Real.log m ≤ ℓ := fun N h => by
    rw [hℓ]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
  have w880112 : ∀ N : ℕ, N ≤ w962158 → (N : ℝ) ≤ ℓ := fun N h =>
    (le_mul_of_one_le_right (Nat.cast_nonneg N) w225177).trans (w515152 N h)
  have w788689 : 2 ≤ ℓ := by have := w880112 2 (by omega); push_cast at this; linarith
  have w848464 : 1 ≤ ℓ := by linarith
  have w122429 : 0 ≤ ℓ := by linarith
  have w854027 : (M : ℝ) + b + 1 ≤ ℓ := by have := w880112 (M + b + 1) (by omega); push_cast at this; linarith
  have w033673 : ℓ ^ c ≤ m := by rw [hℓ]; exact hlc
  have w437162 : ℓ ≤ ℓ ^ c := le_self_pow₀ w848464 (by omega)
  have w137811 : ℓ ≤ m := w437162.trans w033673
  have w991037 : 0 ≤ ℓ ^ c := pow_nonneg w122429 c
  have w148255 : Real.log q ≤ ℓ := w671071.trans (w515152 _ (by omega))
  have w154330 : Real.log T ≤ ℓ := by rw [hT, Real.log_pow]; exact w515152 w067630 w050586
  have w136265 : T ^ w720778 = T ^ ((w269095 + A) * 20) * T ^ Z * T := by rw [w434634, pow_succ, pow_add]
  have hxx : 4 / (T ^ Z)⁻¹ + 8 ≤ T ^ w720778 := by
    rw [div_inv_eq_mul, w136265]
    have h3 : T ^ Z * 200 ≤ T ^ Z * T := mul_le_mul_of_nonneg_left w802001 (w735590 Z).le
    have h4 := mul_le_mul_of_nonneg_right (w984735 ((w269095 + A) * 20)) (mul_pos (w735590 Z) w404670).le
    have h5 := w984735 Z
    linarith
  obtain ⟨ω, lo, w206306, w384177, w223238, w503192, hΛ⟩ :=
    hx₀ (T ^ w720778) (w960908.trans (w989954.trans (w479972 w720778 (by omega)))) (T ^ Z)⁻¹
      (inv_pos.2 (w735590 Z)) (inv_le_one_of_one_le₀ (w984735 Z)) hxx
  have w316904 : T ^ w269095 ≤ (lo : ℝ) := by
    have h1 := w438916 (w269095 + 1) w720778 (by omega)
    rw [pow_succ] at h1
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ T) (w735590 w269095).le
    have h3 := w984735 w269095
    linarith
  have w621553 : (1 : ℝ) ≤ lo := (w984735 w269095).trans w316904
  have w492727 : 2 * (lo : ℝ) ≤ T ^ (w720778 + 1) := by
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left (by linarith : (8 : ℝ) ≤ T) (w735590 w720778).le
    linarith
  have w146394 : Real.log (2 * (lo : ℝ)) ≤ ℓ := by
    have h1 : Real.log (2 * (lo : ℝ)) ≤ Real.log (T ^ (w720778 + 1)) := Real.log_le_log (by linarith) w492727
    rw [hT, ← pow_mul, Real.log_pow] at h1
    exact h1.trans (w515152 _ (by omega))
  have w184674 : T ^ ((w269095 + A) * 20) ≤ ω.Λ := by
    have hz := (w735590 Z).ne'
    have e1 : (T ^ Z)⁻¹ * T ^ w720778 / 40 = T ^ ((w269095 + A) * 20) * T * ((T ^ Z)⁻¹ * T ^ Z) / 40 := by
      rw [w136265]; ring
    rw [inv_mul_cancel₀ hz, mul_one] at e1
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (40 : ℝ) ≤ T) (w735590 ((w269095 + A) * 20)).le
    linarith
  have hP1 : (T ^ w482318 * T) ^ c' ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact w438916 _ _ w537358
  have hP2 : (T ^ w482318 * T) ^ w879939 ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact w438916 _ _ w390048
  have w169846 : (T ^ w482318 * T ^ A) ^ cH ≤ T ^ W := by rw [← pow_add, ← pow_mul]; exact w438916 _ _ w785563
  have w590447 : T ^ W ≤ T ^ w269095 := w438916 _ _ (by omega)
  have w212454 : T ^ W ≤ (lo : ℝ) := w590447.trans w316904
  have w439742 : T ^ W ≤ ω.Λ := w590447.trans ((w438916 _ _ (by omega)).trans w184674)
  have w519258 : 1 ≤ T ^ W := w984735 W
  have w828553 : T ^ w610521 = (m : ℝ) ^ M := by rw [hT, ← pow_mul, hM]
  have w547775 : ∀ X : ℝ, 0 ≤ X → X ≤ T ^ W → 2 * (lo : ℝ) * X ≤ (q : ℝ) ^ M := fun X w966046 hX =>
    w248506 w857782 hu0.le w396826 w492727 (by rw [← w463283, w828553]) w966046 hX
  obtain ⟨w375572, w993572⟩ : ∃ n : ℕ, n = M + ⌈ℓ ^ c⌉₊ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ n : ℕ, n = M * (2 * m + 1) + 2 * m + w375572 + b := ⟨_, rfl⟩
  have w726524 : ∀ X : ℝ, 0 ≤ X → X ≤ (T ^ W) ^ (2 * m + 1) →
      (2 * (lo : ℝ)) ^ (2 * m) * X ≤ (q : ℝ) ^ k := fun X w966046 hX =>
    w004665 w857782 hu0.le w396826 w154189 (by linarith) w492727 (by rw [← w463283, w828553]) w966046 hX (by omega)
  have w663708 : (T ^ w482318 * T) ^ w879939 ≤ (q : ℝ) ^ b := by
    calc (T ^ w482318 * T) ^ w879939 ≤ T ^ W := hP2
      _ = (m : ℝ) ^ b := by rw [hT, ← pow_mul, w700477]
      _ ≤ (q : ℝ) ^ b := pow_le_pow_left₀ hu0.le w396826 b
  have w780808 : Real.exp (ℓ ^ c) ≤ (q : ℝ) ^ ⌈ℓ ^ c⌉₊ := by
    calc Real.exp (ℓ ^ c) ≤ Real.exp (⌈ℓ ^ c⌉₊ : ℝ) := Real.exp_le_exp.2 (Nat.le_ceil _)
      _ = Real.exp 1 ^ ⌈ℓ ^ c⌉₊ := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (q : ℝ) ^ ⌈ℓ ^ c⌉₊ := pow_le_pow_left₀ (Real.exp_pos 1).le hq3 _
  have hceil : (⌈ℓ ^ c⌉₊ : ℝ) < ℓ ^ c + 1 := Nat.ceil_lt_add_one w991037
  have w942730 : (k : ℝ) ≤ (w548221 : ℝ) * m := by
    rw [hk, w993572, hKC]
    push_cast
    have h1 : ((2 * M + b + 1 : ℕ) : ℝ) ≤ ((2 * M + b + 1 : ℕ) : ℝ) * m :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hu1
    push_cast at h1
    linarith
  have w881697 : (k : ℝ) * Real.log q ≤ (m : ℝ) * ℓ ^ 2 := by
    calc (k : ℝ) * Real.log q ≤ ((w548221 : ℝ) * m) * (((a + 1 : ℕ) : ℝ) * Real.log m) :=
          mul_le_mul w942730 w671071 w563214 (by positivity)
      _ = (m : ℝ) * (((w548221 * (a + 1) : ℕ) : ℝ) * Real.log m) := by push_cast; ring
      _ ≤ (m : ℝ) * ℓ := mul_le_mul_of_nonneg_left (w515152 _ (by omega)) hu0.le
      _ ≤ (m : ℝ) * ℓ ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ w848464 (by norm_num)) hu0.le
  have w963948 : (k : ℝ) * Real.log q ≤ T := by
    have h1 : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ w122429 w137811 2
    have h2 := mul_le_mul_of_nonneg_left h1 hu0.le
    have h3 : (m : ℝ) * (m : ℝ) ^ 2 = (m : ℝ) ^ 3 := by ring
    linarith only [w881697, h2, h3, w092051]
  have hnb : ((w375572 + b : ℕ) : ℝ) * Real.log q ≤ ℓ ^ (c + 2) := by
    have h1 : ((w375572 + b : ℕ) : ℝ) ≤ ℓ * ℓ ^ c := by
      rw [w993572]; push_cast
      have := mul_le_mul_of_nonneg_right w788689 w991037
      linarith
    calc ((w375572 + b : ℕ) : ℝ) * Real.log q ≤ (ℓ * ℓ ^ c) * ℓ :=
          mul_le_mul h1 w148255 w563214 (mul_nonneg w122429 w991037)
      _ = ℓ ^ (c + 2) := by ring
  have w238992 : Real.exp (L * η) ≤ 2 * (m : ℝ) ^ a := w214820.trans w801041
  have w067279 := (w828649 (c := c) (c' := c') (w482318 := w482318) hu0.le w989954 (by linarith) w076856.le w460386
    (mul_nonneg (Nat.cast_nonneg k) w563214) w963948 w122429 (w033673.trans w989954)).trans (w438916 (c' + w482318 + c + 5) w269095 (by omega))
  have w535351 := w221156 (β := T ^ w482318) (by linarith) hu0 (w735590 w482318).le w076856.le w238992
    (w070823 (a + c + 2) (by omega))
  have w776354 : (Real.exp (L * η) * (m : ℝ) ^ 2) ^ 2 ≤ T :=
    (w217551 (by linarith) w076856.le w238992).trans (le_of_eq (by rw [hT, w108647]))
  have w834257 : 8 * (c : ℝ) * m ≤ T := by
    have := mul_le_mul_of_nonneg_right w851464 hu0.le
    linarith
  have w578022 : 4 * ((m : ℝ) ^ 2 * (T ^ w482318 * Real.exp (L * η) * (m : ℝ) ^ c)) ≤
      T ^ w482318 * Real.exp (K * η) := by
    calc 4 * ((m : ℝ) ^ 2 * (T ^ w482318 * Real.exp (L * η) * (m : ℝ) ^ c)) =
          T ^ w482318 * (4 * (m : ℝ) ^ (c + 2) * Real.exp (L * η)) := by ring
      _ ≤ T ^ w482318 * Real.exp (K * η) := mul_le_mul_of_nonneg_left htop (w735590 w482318).le
  have w998374 : ((2 * m : ℕ) : ℝ) * Real.log (2 * (lo : ℝ)) ≤ T := by
    push_cast
    have h1 := mul_le_mul_of_nonneg_left (w146394.trans w137811) (by linarith : (0 : ℝ) ≤ 2 * m)
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ m) (by positivity : (0 : ℝ) ≤ m * m)
    have h3 : (m : ℝ) * m * m = (m : ℝ) ^ 3 := by ring
    linarith
  have w743664 : T ≤ T ^ w269095 := w479972 w269095 (by omega)
  have w251178 : (T ^ A)⁻¹ ≤ 1 / T := by rw [one_div]; exact inv_anti₀ w404670 (w479972 A hA1)
  have w239805 : (T ^ w482318)⁻¹ ≤ ((T ^ A)⁻¹ / T) ^ 4 := by
    rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
    exact inv_anti₀ (w735590 _) (w438916 _ _ (by omega))
  have w147832 : (T ^ w269095 / (T ^ A)⁻¹) ^ 20 ≤ ω.Λ := by
    rw [div_inv_eq_mul, ← pow_add, ← pow_mul]; exact w184674
  obtain ⟨sc, w938523, w626896, w964053, w064481, w550572, w366077, w340349, w548842⟩ := w550297 ω w503192 (by omega)
    w998374 (by linarith) w743664 (inv_pos.2 (w735590 A)) w251178 (inv_pos.2 (w735590 w482318)) w239805 w147832
  obtain ⟨sc₁, w563930, w709795, w952356, w310858, w142746, w596979, w443357, w750563⟩ := w550297 ω w503192 le_rfl
    (by rw [Nat.cast_one, one_mul]; linarith) (by linarith) w743664 (inv_pos.2 (w735590 A)) w251178
    (inv_pos.2 (w735590 w482318)) w239805 w147832
  obtain ⟨g, w312361, w486733, w333139⟩ : ∃ g : w566519, g.β = T ^ w482318 ∧ g.η = η ∧ g.K = K :=
    ⟨⟨T ^ w482318, η, K, w735590 w482318, w458178, w103363⟩, rfl, rfl, rfl⟩
  have w193087 : ∀ (j : ℕ) (T₀ : ℝ), T ≤ T₀ → T₀ ^ j ≤ T ^ w482318 → (T ^ w482318 * T₀) ^ j ≤ T ^ W →
      (T ^ Z)⁻¹ ≤ (T₀ ^ j)⁻¹ → w386538 j sc g T₀ := fun j T₀ h1 h2 h3 h4 => by
    unfold w386538
    rw [w333139, w486733, w312361, w340349, w938523, w548842, Nat.floor_natCast]
    exact ⟨w355290.trans h1, w731737.trans h1, h2, h3.trans w212454, h3.trans w439742, rfl, w223238.w124723 h4, le_rfl⟩
  have w080981 : ∀ j : ℕ, j ≤ A → (T ^ w482318 * T) ^ j ≤ T ^ W → w111917 j sc g := fun j hj h3 => by
    unfold w111917
    rw [w064481, w312361, w550572, w964053]
    refine ⟨⟨inv_anti₀ (w735590 j) (w438916 _ _ hj), le_rfl⟩, w193087 j T le_rfl (w438916 _ _ (by omega)) h3 ?_⟩
    exact inv_anti₀ (w735590 j) (w438916 _ _ (by omega))
  have w146135 : T ≤ T ^ A := w479972 A hA1
  have w263333 : (T ^ A) ^ cH ≤ T ^ w482318 := by rw [← pow_mul]; exact w438916 _ _ (by omega)
  have w888973 : w386538 cH sc g (T ^ A) :=
    w193087 cH (T ^ A) w146135 w263333 w169846
      (inv_anti₀ (pow_pos (w735590 A) cH) (by rw [← pow_mul]; exact w438916 _ _ (by omega)))
  have w126418 : T ^ W ≤ (T ^ W) ^ (2 * m + 1) := le_self_pow₀ w519258 (by omega)
  have w300150 : ∀ j : ℕ, 0 ≤ (T ^ w482318 * T) ^ j := fun j => (pow_pos (mul_pos (w735590 w482318) w404670) j).le
  have w750003 : 0 ≤ (T ^ w482318 * T ^ A) ^ cH := (pow_pos (mul_pos (w735590 w482318) (w735590 A)) cH).le
  refine ⟨{
      sc := sc, sc₁ := sc₁, g := g, L := L, q₀ := ⟨q, hqp⟩, ℓ := ℓ,
      b := b,
      w375572 := w375572,
      k := k,
      T' := T ^ A,
      n_eq := w626896, n₁ := w709795, ω₁ := w563930.trans w938523.symm, T₁ := w952356.trans w964053.symm,
      e₁ := w310858.trans w064481.symm, τ₁ := w142746.trans w550572.symm, G₁ := w596979.trans w366077.symm,
      lo₁ := w443357.trans w340349.symm, Y₁ := w750563.trans w548842.symm, w507635 := w186593, w698387 := w788689,
      w272391 := by rw [w548842, w340349]; linarith,
      w038052 := w080981 c' (by omega) hP1,
      w003863 := by rw [w548842]; exact w146394,
      w740741 := w137811, w358998 := w033673,
      w551512 := by rw [w486733]; exact w886686,
      w449399 := by rw [w486733]; exact w642288,
      w562556 := by rw [w312361, w486733, w333139]; exact w578022,
      w127995 := by rw [w964053]; exact w070823 c' (by omega),
      w248289 := by rw [w548842, w312361, w964053]; exact w726524 _ (w300150 c') (hP1.trans w126418),
      w388802 := w881697,
      w467997 := fun n _ => by
        rw [w548842, w312361, w964053]
        exact ⟨(w547775 _ (w300150 c') hP1).trans (w890949 _ _ (by omega)), w780808.trans (w890949 _ _ (by omega))⟩,
      w920849 := w080981 w879939 (by omega) hP2,
      w993878 := by rw [w964053]; exact w679150,
      w755441 := by rw [w333139]; exact hKL,
      w614845 := by rw [w486733, w964053]; exact w012822,
      w233750 := by rw [w312361, w964053]; exact w663708,
      w796229 := by rw [w548842, w312361, w964053]; exact (w547775 _ (w300150 w879939) hP2).trans (w890949 _ _ (by omega)),
      w354613 := by omega,
      w987983 := by rw [w964053]; exact w963948,
      w085183 := by
        rw [w548842, w312361, w964053, pow_mul (T ^ w482318 * T) w879939]
        exact w726524 _ (pow_nonneg (w300150 w879939) _) (pow_le_pow_left₀ (w300150 w879939) hP2 _),
      w475851 := by
        rw [w312361]; exact (pow_le_pow_left₀ hu0.le w989954 _).trans (w438916 _ _ (by omega)),
      w425495 := by rw [w312361, w486733, w366077]; exact w067279,
      depth_le := by rw [w312361, w486733, w964053]; exact w535351,
      w146888 := by rw [w964053]; exact w146135,
      w813536 := by rw [w064481],
      w795916 := w888973,
      w668008 := by rw [w312361, w366077]; exact w169846.trans w590447,
      w129711 := by rw [w550572]; exact inv_anti₀ (pow_pos (w735590 A) cH) w263333,
      w350539 := by rw [w312361, w550572],
      w455031 := by rw [w548842, w312361]; exact w726524 _ w750003 (w169846.trans w126418),
      w347380 := by rw [w548842, w312361]; exact (w547775 _ w750003 w169846).trans (w890949 _ _ (by omega)),
      w319990 := by rw [w486733, w964053]; exact w776354,
      w767006 := by rw [w486733]; exact w142431,
      w118387 := by rw [w486733]; exact w052094,
      w899194 := hnb,
      w394508 := by rw [w964053]; exact w154330,
      w406701 := by rw [w486733]; exact w978798,
      w529335 := by rw [w964053]; exact w834257 }, hℓ.le⟩

end w883580
