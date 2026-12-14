module

public import P.M91130
public import P.M74928
public import P.M68864
public import P.M32426

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base

open w883580 w357961 w357961.w080701 w903466

set_option maxHeartbeats 800000 in
theorem choice : ∀ w328809 : ℝ, 0 < w328809 → ∀ w153377 : ℝ, ∃ C w915899 : ℝ, w153377 ≤ C ∧
    ∀ ϑ h₀ a : ℝ, 0 < ϑ → 0 < h₀ → ∀ C₁ K c₀ : ℕ, ∃ (a' : ℝ) (c : ℕ), c₀ ≤ c ∧
    ∀ ce : ℕ, 20 ≤ ce → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∃ N eq eq₁ : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ x ^ a' ∧ eq₁ ≤ eq ∧
      (w153377 + 2 * w328809) * n * Real.log n ≤ eq₁ * Real.log 2 ∧ (eq : ℝ) * Real.log 2 ≤ C * n * Real.log n ∧
    ∀ (sc : w816080) (h : ℝ), w665743.w864537 ce c B x sc h → n ≤ sc.n → sc.n ≤ 2000 * n →
    ∃ (Θ : ℝ) (kl w202795 w625294 R W : ℕ),
      w437033 ce C₁ c₀ B x sc h η ((n : ℝ) ^ (-w328809)) Θ n ⌈((n : ℝ) ^ (-w328809))⁻¹ ^ 2⌉₊ kl w202795 w625294 R ∧
      x ≤ Θ ∧ (R : ℝ) ≤ w964453 h * Θ ^ (C₁ + 1) ∧ Real.log w625294 ≤ w915899 * n * Real.log n ∧
      ((C₁ : ℝ) / (n : ℝ) ^ (-w328809)) ^ n * sc.T ^ c₀ ≤ ((2 ^ eq₁ : ℕ) : ℝ) ∧
      ((2 ^ eq₁ : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ eq : ℕ) : ℝ) ∧
      ((2 ^ eq : ℕ) : ℝ) * sc.T ^ 10 ≤ W ∧
      (W : ℝ) * (C₁ : ℝ) ^ n * ((⌈((n : ℝ) ^ (-w328809))⁻¹ ^ 2⌉₊ : ℝ) * n) ^ C₁ * sc.T ^ c₀ ≤ w625294 ∧
      (w625294 : ℝ) * (C₁ : ℝ) ^ n * ((⌈((n : ℝ) ^ (-w328809))⁻¹ ^ 2⌉₊ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c₀ ≤
        Real.exp (3 * sc.n * Real.log sc.Y) ∧
      Θ ^ (2 * K) ≤ N ∧ (N : ℝ) ≤ Θ ^ (2 * K + 1) := by
  intro w328809 w186227 w153377
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = |w153377| + 2 * w328809 + 4 := ⟨_, rfl⟩
  have w671926 : 0 ≤ A := by rw [hA]; linarith [abs_nonneg w153377]
  refine ⟨A + 3, A + 7, by rw [hA]; linarith [le_abs_self w153377], ?_⟩
  intro ϑ h₀ a w370961 hh₀ C₁ K c₀
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : ℝ, a₁ = |a| + 2 * w328809 + 3 := ⟨_, rfl⟩
  have w171635 : 3 ≤ a₁ := by rw [ha₁]; linarith [abs_nonneg a]
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (⌈a₁⌉₊ * (2 * K + 1) + 1) * c₀ + ⌈a₁⌉₊ + ⌈A + 8⌉₊ + ⌈w328809⌉₊ + 2000 :=
    ⟨_, rfl⟩
  obtain ⟨hc1, hca, w674239, w970366, w265813, w904371⟩ := w414292.w367823 w186227 w671926 w171635 hc
  refine ⟨a₁ * (2 * K + 1), c, w904371, ?_⟩
  intro ce hce B
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w590891 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have w087246 : (0 : ℝ) ≤ C₁ := Nat.cast_nonneg _
  have w105579 : 0 ≤ 8 * (C₁ : ℝ) * (2 * w328809 + 2) := by positivity
  have w358612 : 0 ≤ 8 * ((c₀ : ℝ) + 10) * |B| / ϑ := by positivity
  have w862949 : 0 ≤ 8 * |Real.log C₁| := by positivity
  have w343697 : 0 ≤ Real.log 10 / w328809 := div_nonneg w590891.le w186227.le
  have w330112 : 0 ≤ (A + 5) * Real.log 2 := mul_nonneg (by linarith) hL2.le
  have w622047 : 0 ≤ |B| := abs_nonneg B
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |B| + w328809 + C₁ + (A + 7) + 8 * (C₁ : ℝ) * (2 * w328809 + 2) +
      8 * ((c₀ : ℝ) + 10) * |B| / ϑ + 8 * |Real.log C₁| + Real.log 10 / w328809 + (A + 5) * Real.log 2 + 10 :=
    ⟨_, rfl⟩
  have w860498 : |B| ≤ M := by rw [hM]; linarith
  have w999006 : w328809 ≤ M := by rw [hM]; linarith
  have w513626 : (C₁ : ℝ) ≤ M := by rw [hM]; linarith
  have w091560 : A + 7 ≤ M := by rw [hM]; linarith
  have w282670 : 8 * (C₁ : ℝ) * (2 * w328809 + 2) ≤ M := by rw [hM]; linarith
  have w770179 : 8 * ((c₀ : ℝ) + 10) * |B| / ϑ ≤ M := by rw [hM]; linarith
  have w854334 : 8 * |Real.log C₁| ≤ M := by rw [hM]; linarith
  have w808391 : Real.log 10 / w328809 ≤ M := by rw [hM]; linarith
  have w719685 : (A + 5) * Real.log 2 ≤ M := by rw [hM]; linarith
  have w741977 : 10 ≤ M := by rw [hM]; linarith
  clear w105579 w358612 w862949 w343697 w330112 hM
  obtain ⟨x₀, hx₀⟩ := w656762.w798952 h₀ ϑ M hh₀ w370961
  refine ⟨x₀, fun x hx η w387727 w527486 n hn1 hn2 => ?_⟩
  obtain ⟨e1, e2, w694113, w033666, w574061, w727708⟩ := hx₀ x hx
  have w117650 : (100 : ℝ) ≤ x :=
    ((by norm_num : (100 : ℝ) ≤ 10 ^ 2).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans e1
  have w619423 : (10 : ℝ) ^ 5000 ≤ x ∨ False := Or.inl e1
  clear e1 hx₀
  obtain ⟨w328808, w006910⟩ := w414292.w606485 w117650 w741977 w574061
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have w874153 : (16 : ℝ) ≤ x := by linarith
  have w804065 : 0 ≤ Real.log x := by linarith
  have hrp : ∀ {y z : ℝ}, y ≤ z → x ^ y ≤ x ^ z := fun h => Real.rpow_le_rpow_of_exponent_le hx1 h
  obtain ⟨w143865, w715728, hnx, w452441, w926729, w797673⟩ := w414292.w107878 w370961 hx1 hn1 hn2 w694113 w033666
  obtain ⟨w727141, hε0, w195725, w243605, w638862⟩ := w414292.w238004 w186227 w143865 (w808391.trans w926729)
  set ε : ℝ := (n : ℝ) ^ (-w328809) with hε
  have w066768 : 1 ≤ Real.log n := by linarith
  have w470214 : ε⁻¹ ≤ x ^ w328809 := by rw [w727141]; exact Real.rpow_le_rpow w143865.le hnx w186227.le
  obtain ⟨w169478, w413519, w572816⟩ := w414292.w368282 w143865 hε0 w243605 w195725 w066768 w874153 w470214
  set κ : ℕ := ⌈ε⁻¹ ^ 2⌉₊ with hκ
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℝ, Θ = x ^ a₁ := ⟨_, rfl⟩
  have w719298 : x ≤ Θ := by rw [hΘ]; simpa using hrp (show (1 : ℝ) ≤ a₁ by linarith)
  have w130767 : x ^ 2 ≤ Θ := by rw [hΘ, ← Real.rpow_two]; exact hrp (by linarith)
  have w263410 : (κ : ℝ) ≤ Θ := w572816.trans (by rw [hΘ]; exact hrp (by rw [ha₁]; linarith [abs_nonneg a]))
  have w886349 : ε⁻¹ ≤ Θ := w470214.trans (by rw [hΘ]; exact hrp (by rw [ha₁]; linarith [abs_nonneg a]))
  have w075696 : (n : ℝ) ≤ Θ := hnx.trans w719298
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = (n : ℝ) * Real.log n := ⟨_, rfl⟩
  have w122429 : 0 ≤ ℓ := by rw [hℓ]; exact mul_nonneg w143865.le (by linarith)
  have w863059 : Real.log n ≤ ℓ := by rw [hℓ]; exact le_mul_of_one_le_left (by linarith) (by linarith)
  have w719602 : (A + 5) * Real.log 2 ≤ ℓ := by linarith
  have w099914 : ℓ ≤ n * Real.log x := by rw [hℓ]; exact mul_le_mul_of_nonneg_left w797673 w143865.le
  have w069681 : n * (ϑ * Real.log x) ≤ ℓ := by rw [hℓ]; exact mul_le_mul_of_nonneg_left w452441 w143865.le
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = ⌈ℓ / Real.log 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨hu1, hu2⟩ := w414292.w545843 w122429
  rw [← hu] at hu1 hu2
  obtain ⟨k₁, hk⟩ : ∃ k₁ : ℕ, k₁ = ⌈A⌉₊ := ⟨_, rfl⟩
  have w578897 : A ≤ k₁ := by rw [hk]; exact Nat.le_ceil A
  have w053627 : (k₁ : ℝ) ≤ A + 1 := by rw [hk]; exact (Nat.ceil_lt_add_one w671926).le
  have w932763 : 0 ≤ (u : ℝ) * Real.log 2 := by positivity
  have w774032 : 1 ≤ Θ ^ (2 * K) := one_le_pow₀ (by linarith)
  have w729679 : (⌈Θ ^ (2 * K)⌉₊ : ℝ) ≤ Θ ^ (2 * K + 1) := by
    have h1 := (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Θ ^ (2 * K))).le
    have h2 : Θ ^ (2 * K) * 2 ≤ Θ ^ (2 * K) * Θ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [pow_succ]
    linarith
  refine ⟨⌈Θ ^ (2 * K)⌉₊, k₁ * u + u, k₁ * u, ?_, ?_, by omega, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ ⌈Θ ^ (2 * K)⌉₊ := w774032.trans (Nat.le_ceil _)
    exact_mod_cast this
  · calc (⌈Θ ^ (2 * K)⌉₊ : ℝ) ≤ Θ ^ (2 * K + 1) := w729679
      _ = x ^ (a₁ * (2 * K + 1)) := by
        rw [hΘ, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        push_cast
        ring_nf
  · have e : (w153377 + 2 * w328809) * n * Real.log n = (w153377 + 2 * w328809) * ℓ := by rw [hℓ]; ring
    rw [e]
    have h1 : A * ℓ ≤ k₁ * (u * Real.log 2) := mul_le_mul w578897 hu1 w122429 (Nat.cast_nonneg _)
    have h2 : (w153377 + 2 * w328809) * ℓ ≤ A * ℓ :=
      mul_le_mul_of_nonneg_right (by rw [hA]; linarith [le_abs_self w153377])              w122429
    push_cast
    linarith
  · have e : (A + 3) * n * Real.log n = (A + 3) * ℓ := by rw [hℓ]; ring
    rw [e]
    have h1 : ((k₁ : ℝ) + 1) * (u * Real.log 2) ≤ (A + 2) * (ℓ + Real.log 2) :=
      mul_le_mul (by linarith) hu2 w932763 (by linarith)
    push_cast
    linarith
  intro sc h hS hs1 w344415
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc1
  obtain ⟨w857782, w254762, w112154, w306346, w459679, w911410, w420806, w829511, w446616⟩ := w061106.w831346 hx1 hc0 hS
  have w767044 : 0 < h := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w145571 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg w306346
  have w474688 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w458178 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) w387727
  have w103363 : η ≤ 1 / 50 := w527486.trans e2
  have w198273 : η⁻¹ ≤ x ^ |a| := by
    have h1 : η⁻¹ ≤ (x ^ (-a))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hx0 _) w387727
    rw [Real.rpow_neg hx0.le, inv_inv] at h1
    exact h1.trans (hrp (le_abs_self a))
  have w557641 : 0 ≤ Real.log ε⁻¹ := by rw [w195725]; exact mul_nonneg w186227.le (by linarith)
  have w028141 : Real.log ε⁻¹ ≤ w328809 * Real.log x := by rw [w195725]; exact mul_le_mul_of_nonneg_left w797673 w186227.le
  obtain ⟨w193087, w665466, w312361⟩ := w061106.w237551 hS w767044 w458178 w103363 w874153 w328808 w186227 w999006 w574061 w198273 w557641 w028141
    w904371 w674239 (by rw [ha₁] at w265813; linarith)
  have w434634 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) w804065
  have w332441 : |B| * Real.log x ≤ M * Real.log x := mul_le_mul_of_nonneg_right w860498 w804065
  have w604339 : Real.log sc.Y ≤ M * Real.log x := by linarith [hS.w771002]
  have w593036 : Real.log (h * sc.T) ≤ c * Real.log (h * sc.T) := le_mul_of_one_le_left w145571 (by linarith)
  have w180880 : Real.log (h * sc.T) ≤ |B| * Real.log x := by linarith [hS.w771002]
  have w280312 : ((c₀ : ℝ) + 10) * Real.log sc.T ≤ ℓ / 8 := by
    have h1 : 8 * ((c₀ : ℝ) + 10) * |B| / ϑ ≤ n := w770179.trans w715728
    rw [div_le_iff₀ w370961] at h1
    have h2 : ((c₀ : ℝ) + 10) * Real.log sc.T ≤ ((c₀ : ℝ) + 10) * (|B| * Real.log x) :=
      mul_le_mul_of_nonneg_left (w420806.trans w180880) (by positivity)
    have h3 : 8 * ((c₀ : ℝ) + 10) * |B| * Real.log x ≤ n * ϑ * Real.log x := mul_le_mul_of_nonneg_right h1 w804065
    linarith
  have w508285 : (C₁ : ℝ) ≤ n := w513626.trans w715728
  have w017159 : (C₁ : ℝ) * Real.log (κ * n) ≤ ℓ / 8 := by
    have h1 : 8 * (C₁ : ℝ) * (2 * w328809 + 2) ≤ n := w282670.trans w715728
    have h2 : (C₁ : ℝ) * Real.log (κ * n) ≤ C₁ * ((2 * w328809 + 2) * Real.log n) := mul_le_mul_of_nonneg_left w413519 w087246
    have h3 : 8 * (C₁ : ℝ) * (2 * w328809 + 2) * Real.log n ≤ n * Real.log n :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    rw [hℓ]
    linarith
  have w351898 : (C₁ : ℝ) ≤ Real.exp (Real.log n / 8) := by
    rcases Nat.eq_zero_or_pos C₁ with h0 | h0
    · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
    · have w819175 : (0 : ℝ) < C₁ := by exact_mod_cast h0
      refine w414292.v175911             w819175 ?_
      have := le_abs_self (Real.log C₁)
      linarith
  have w400209 : (C₁ : ℝ) ^ n ≤ Real.exp (ℓ / 8) := by
    calc (C₁ : ℝ) ^ n ≤ Real.exp (Real.log n / 8) ^ n := pow_le_pow_left₀ w087246 w351898 n
      _ = Real.exp (ℓ / 8) := by rw [← Real.exp_nat_mul, hℓ]; congr 1; ring
  have w238992 : ((κ : ℝ) * n) ^ C₁ ≤ Real.exp (ℓ / 8) :=
    w414292.w205747 (by positivity) (by linarith) w017159
  have w303042 : sc.T ^ c₀ ≤ Real.exp (ℓ / 8) := w414292.w205747 w404670.le (by linarith) (by linarith)
  have w370334 : sc.T ^ 10 ≤ Real.exp (ℓ / 8) :=
    w414292.w205747 w404670.le (by linarith)
      (by push_cast; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) c₀) w474688])
  have w565682 : ∀ k : ℕ, ((C₁ : ℝ) / ε) ^ k ≤ Real.exp (k * ((1 + w328809) * Real.log n)) := by
    intro k
    refine w414292.w205747 (div_nonneg w087246 hε0.le)
      (mul_nonneg (Nat.cast_nonneg k) (mul_nonneg (by linarith) (by linarith))) ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    rcases Nat.eq_zero_or_pos C₁ with h0 | h0
    · rw [h0, Nat.cast_zero, zero_div, Real.log_zero]
      exact mul_nonneg (by linarith) (by linarith)
    · have w819175 : (0 : ℝ) < C₁ := by exact_mod_cast h0
      rw [div_eq_mul_inv, Real.log_mul   w819175.ne' (inv_pos.2 hε0).ne', w195725]
      have := Real.log_le_log w819175 w508285
      linarith
  have w684121 : ((C₁ : ℝ) / ε) ^ n ≤ Real.exp ((1 + w328809) * ℓ) := (w565682 n).trans_eq (by rw [hℓ]; ring_nf)
  have w671118 : ((C₁ : ℝ) / ε) ^ (2 * n) ≤ Real.exp ((2 + 2 * w328809) * ℓ) :=
    (w565682 (2 * n)).trans_eq (by rw [hℓ]; push_cast; ring_nf)
  obtain ⟨w182861, w271105, w727727, w148024, w377287, w833170, w704080⟩ := w061106.w265185 hA w186227 w122429 w719602 w578897 w053627 hu1 hu2 w684121 w671118
    w400209 w238992 w303042 w370334 (pow_nonneg (div_nonneg w087246 hε0.le) _) (by positivity) (by positivity) (pow_nonneg w404670.le _)
  have w824461 : Real.log (((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ)) ≤ (A + 7) * n * Real.log n := by
    rw [w271105, Real.log_exp, show (A + 7) * n * Real.log n = (A + 7) * ℓ by rw [hℓ]; ring]
    exact w182861
  have w514523 : Real.log (((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ)) ≤ Θ := by
    rw [w271105, Real.log_exp]
    have h1 : (A + 7) * ℓ ≤ M * ℓ := mul_le_mul_of_nonneg_right w091560 w122429
    have h2 : ℓ ≤ x * Real.log x := w099914.trans (mul_le_mul_of_nonneg_right hnx w804065)
    have h3 : M * ℓ ≤ M * (x * Real.log x) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have h4 : 0 ≤ M * Real.log x := mul_nonneg (by linarith) w804065
    linarith
  have w981415 : (sc.n : ℝ) * Real.log sc.Y ≤ x ^ 2 :=
    (mul_le_mul w446616 w604339 w459679 (by linarith)).trans w727708
  have w910656 : x ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have w630621 : x ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact hS.w487912
    have h1 : (x ^ (c : ℝ)) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_pos_of_pos hx0 _).le w630621 (by norm_num)
    rw [← Real.rpow_mul hx0.le] at h1
    refine le_trans ?_ h1
    rw [← Real.rpow_two]
    exact hrp (by linarith)
  have w706548 : sc.e ≤ sc.T ^ (-20 : ℝ) := by
    rw [hS.w314360, Real.rpow_neg w404670.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos w404670 _) (pow_le_pow_right₀ w857782 hce)
  have w731313 : Θ ^ c₀ ≤ sc.T := by
    have w630621 : x ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact hS.w487912
    rw [hΘ, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    exact (hrp hca).trans w630621
  have hϖ : (w964453 h : ℝ) = 2 / 5 * h := by rw [w964453, Real.coe_toNNReal _ (by linarith)]
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌈(w964453 h : ℝ) * Θ ^ C₁⌉₊ := ⟨_, rfl⟩
  have w551013 : (R : ℝ) ≤ (w964453 h : ℝ) * Θ ^ (C₁ + 1) := by
    have w584268 : 1 ≤ Θ ^ C₁ := one_le_pow₀ (by linarith)
    have hy : 1 ≤ (w964453 h : ℝ) * Θ ^ C₁ := by
      rw [hϖ]
      have : (1 : ℝ) ≤ 2 / 5 * h := by linarith [sc.w487912]
      exact one_le_mul_of_one_le_of_one_le this w584268
    have h1 : (R : ℝ) ≤ (w964453 h : ℝ) * Θ ^ C₁ + 1 := by
      rw [hR]; exact (Nat.ceil_lt_add_one (by linarith)).le
    have h2 : (w964453 h : ℝ) * Θ ^ C₁ * 2 ≤ (w964453 h : ℝ) * Θ ^ C₁ * Θ :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [pow_succ, ← mul_assoc]
    linarith
  have w139572 : ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c₀ ≤
      Real.exp (3 * sc.n * Real.log sc.Y) := by
    have w952345 : (h * sc.T) ^ c₀ ≤ Real.exp (Real.log sc.Y) :=
      w414292.w205747 (by linarith) w459679
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast w904371) w145571).trans w911410)
    have w108896 : (A + 8) * Real.log x ≤ Real.log sc.Y := by
      have h1 := mul_le_mul_of_nonneg_right w970366 w804065
      linarith
    have hsn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.w098468
    have w456038 : (A + 8) * ℓ ≤ (A + 8) * (n * Real.log x) := mul_le_mul_of_nonneg_left w099914 (by linarith)
    have w475049 : n * ((A + 8) * Real.log x) ≤ n * Real.log sc.Y := mul_le_mul_of_nonneg_left w108896 w143865.le
    have w303567 : (n : ℝ) * Real.log sc.Y ≤ sc.n * Real.log sc.Y :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hs1) w459679
    have w050665 : ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) ≤ Real.exp ((A + 7) * ℓ) := by
      rw [w271105]; exact Real.exp_le_exp.2 w182861
    exact w061106.w298991 w671926 w122429 w050665 w400209 w238992 w952345 (by positivity) (by positivity)
      (pow_nonneg (by linarith) _) (by linarith) (le_mul_of_one_le_left w459679 hsn)
  have w192551 : w437033 ce C₁ c₀ B x sc h η ε Θ n κ ⌈Real.log ε⁻¹ / η⌉₊ ⌈Real.log 2 / η⌉₊
      (2 ^ (k₁ * u + u + 2 * u)) R :=
    { w370779 := w920300.v468098.v426013.w924820 hx1 w904371 hS
      hh := w767044
      hη := w458178
      w018422 := w103363
      wide := w193087
      w720465 := w312361
      w350050 := by
        unfold w648824.w841544
        exact ⟨w619423.elim (fun h5 => h5.trans w254762) False.elim, w981415.trans w910656, w706548⟩
      w437426 := w665466
      w069231 := by
        have : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
        omega
      ε_pos := hε0
      w421817 := w638862
      w219194 := rfl
      m_pos := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
      w206267 := hs1
      w937904 := w075696
      w592938 := w263410
      w973488 := w886349
      w713143 := by linarith
      w076532 := by linarith
      w817031 := w731313
      w589959 := by linarith
      w551161 := w981415.trans w130767
      w198321 := by linarith
      w047749 := w198273.trans (by rw [hΘ]; exact hrp (by rw [ha₁]; linarith))
      w510850 := rfl
      w875444 := rfl
      w265841 := w727727
      w880545 := w514523
      w492416 := by rw [hR]; exact Nat.le_ceil _ }
  exact ⟨Θ, ⌈Real.log ε⁻¹ / η⌉₊, ⌈Real.log 2 / η⌉₊, 2 ^ (k₁ * u + u + 2 * u), R, 2 ^ (k₁ * u + u + u), w192551,
    w719298, w551013, w824461, w148024, w377287, w833170, w704080, w139572, Nat.le_ceil _, w729679⟩

end w920300.Base
