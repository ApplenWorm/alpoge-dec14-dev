module

public import P.M00699

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928.w409622

open w883580

private theorem w800468 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k m : ℕ)
    (h : (k : ℝ) * Real.log a ≤ (m : ℝ) * Real.log b) : a ^ k ≤ b ^ m := by
  rw [← Real.exp_log (pow_pos ha k), ← Real.exp_log (pow_pos hb m), Real.log_pow, Real.log_pow]
  exact Real.exp_le_exp.mpr h

set_option maxHeartbeats 800000 in
theorem w150906 : ∀ c' : ℕ, ∃ w269188 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ,
    ∀ {B x w743383 Θ : ℝ} {sc : w816080} {h η : ℝ} {σ : Type} [Fintype σ] [Nonempty σ] {e N : ℕ} {f : σ → ℕ}
      {D o ε : ℝ} {W : σ → ℝ},
    1 ≤ x → w456370 ce c C₀ B x w743383 Θ sc h η (Fintype.card σ) → 0 ≤ D → D ≤ h * Θ → 0 ≤ o →
    o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 / 2 → 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
    (e : ℝ) * Real.log 2 ≤ w743383 → (∀ α, 5 * sc.n ≤ f α) → (∀ α, f α + 2 * sc.n ≤ e) → Θ ^ 25 ≤ N →
    (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (∀ α, 0 ≤ W α ∧ W α ≤ sc.n) →
    w743383 ≤ sc.T / 4 ∧ (5 * sc.n : ℝ) * Real.log 2 ≤ sc.T / 4 ∧ 100 ≤ (e : ℝ) * Real.log 2 ∧ sc.n * Real.log sc.Y ≤ e * Real.log 2 ∧
      Θ ^ 20 ≤ N ∧ (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) ∧
      (∀ α, (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ ((2 ^ f α : ℕ) : ℝ)) ∧
      (∀ α, ((2 ^ f α : ℕ) : ℝ) * (h * sc.T) ^ (2 * c') ≤ ((2 ^ e : ℕ) : ℝ)) ∧
      1 ≤ Θ ^ 3 * Real.sqrt N ∧ Θ ^ 3 * Real.sqrt N ≤ sc.T ∧ N * D + h ≤ h * sc.T ∧
      Real.sqrt N * o + 1 / sc.T ≤ (Θ ^ 10)⁻¹ ∧ ε + η ≤ 1 ∧
      2 * (Θ ^ 3 * Real.sqrt N) + Θ ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T ≤
        Θ ^ 13 * Real.sqrt N ∧
      (N * D + h) - N * ∑ α, h * W α *
          ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) - (2 * c' + 1) * Real.log (h * sc.T)) +
        ((Fintype.card σ * N : ℕ) : ℝ) * h *
          (20 * (ε + η) * sc.n * ((e : ℝ) * Real.log 2) ^ 2 + 10 / ((e : ℝ) * Real.log 2)) ≤
        N * (D - h * (∑ α, W α * ((e : ℝ) - f α)) * Real.log 2) +
          C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2) ∧
      (Real.sqrt N * o + 1 / sc.T) + 2 / sc.T ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) ∧
      (ε + η) + Θ ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) ≤ ε + 2 * η := by
  intro c'
  refine ⟨0, 2, 30, by norm_num, fun ce _ => ⟨4000 * (c' + 12), ?_⟩⟩
  intro B x w743383 Θ sc h η σ _ _ e N f D o ε W hx s hD0 w398151 w116903 w939206 hε0 w316566 w981415 w675488 w082648 hf2 w854617 w690640 hW
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w285456 : (100 : ℝ) ≤ Θ := s.step.ge
  have w423507 : 0 < Θ := by linarith
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w731313 : Θ ^ (4000 * (c' + 12)) ≤ sc.T := s.step.pow_le
  have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ w857782).trans s.w370779.w712866
  have w767044 : 0 < h := by linarith
  have w347194 : sc.T ≤ h * sc.T := le_mul_of_one_le_left w404670.le w420040
  have w831488 : 1 ≤ Real.log (h * sc.T) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (h * sc.T) :=
        Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have w262360 : 0 ≤ Real.log (h * sc.T) := by linarith
  have w043783 := s.w731378
  push_cast at w043783
  have w911698 : (0 : ℝ) ≤ c' := Nat.cast_nonneg c'
  have w500982 : (48000 : ℝ) ≤ sc.n := by
    linarith [mul_le_mul_of_nonneg_left w831488 (by positivity : (0 : ℝ) ≤ 4000 * ((c' : ℝ) + 12))]
  have w143865 : (0 : ℝ) ≤ sc.n := by linarith
  have hn1 : (1 : ℝ) ≤ sc.n := by linarith
  have w916902 : (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : 2 * (c' : ℝ) + 1 ≤ 4000 * ((c' : ℝ) + 12)) w262360]
  have w687364 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log w404670 w347194
  have w154330 : Real.log sc.T ≤ Θ := w687364.trans s.step.hT
  have w565757 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w203211 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have w455866 : 1 ≤ Real.log 4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  obtain ⟨α₀⟩ := ‹Nonempty σ›
  have w828939 : 2 * sc.n ≤ e := by have := hf2 α₀; omega
  have w782798 : 2 * (sc.n : ℝ) ≤ e := by exact_mod_cast w828939
  have hnl : 2 * (sc.n : ℝ) * Real.log 2 ≤ e * Real.log 2 :=
    mul_le_mul_of_nonneg_right w782798 (by linarith)
  have w155323 : 48000 * Real.log 2 ≤ (sc.n : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right w500982 (by linarith)
  have w873707 : 100 ≤ (e : ℝ) * Real.log 2 := by linarith
  have w101576 : w743383 ≤ Θ := s.w183412
  have w458178 : 0 < η := s.w890138
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have w812362 : (Fintype.card σ : ℝ) ≤ Θ := s.step.names
  have hN1 : (1 : ℝ) ≤ N := (one_le_pow₀ w650868).trans w854617
  have w595136 : (0 : ℝ) ≤ N := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ (1 / 4000 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; exact Real.rpow_pos_of_pos w404670 _
  have w589757 : ∀ k : ℕ, u ^ k = sc.T ^ ((k : ℝ) / 4000) := by
    intro k
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    congr 1; ring
  have w000959 : sc.T = u ^ 4000 := by rw [w589757]; norm_num
  have hN2 : (N : ℝ) ≤ u ^ 2 := by
    have h2 : ((2 : ℕ) : ℝ) / 4000 = 1 / 2000 := by norm_num
    rw [w589757, h2]; exact w690640
  have w454894 : Real.sqrt sc.T = u ^ 2000 := by
    rw [Real.sqrt_eq_rpow, w589757]; congr 1; norm_num
  have w573712 : Θ ^ (c' + 12) ≤ u := by
    have h1 : (Θ ^ (c' + 12)) ^ 4000 ≤ u ^ 4000 := by
      rw [← pow_mul, ← w000959, show (c' + 12) * 4000 = 4000 * (c' + 12) by ring]; exact w731313
    exact le_of_pow_le_pow_left₀ (by norm_num) hu0.le h1
  have w116539 : ∀ k : ℕ, k ≤ 12 → Θ ^ k ≤ u := fun k hk =>
    (pow_le_pow_right₀ w650868 (by omega)).trans w573712
  have w546130 : Θ ≤ u := by simpa using w116539 1 (by norm_num)
  have w850548 : (100 : ℝ) ≤ u := w285456.trans w546130
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have w524774 : u ^ 2 ≤ sc.T := by rw [w000959]; exact pow_le_pow_right₀ hu1 (by norm_num)
  have hu2 : 100 * u ≤ u ^ 2 := by nlinarith
  have w961853 : 0 < u⁻¹ := inv_pos.2 hu0
  have hv1 : u⁻¹ ≤ 1 / 100 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 100) w850548; linarith
  have hsN : Real.sqrt N ≤ u := by
    calc Real.sqrt N ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt hN2
      _ = u := Real.sqrt_sq hu0.le
  have w515400 : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN1
  have hTi : 1 / sc.T = u⁻¹ ^ 4000 := by rw [w000959, one_div, inv_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    linarith
  ·
    linarith
  · exact w873707
  ·
    by_cases h0 : 0 ≤ (sc.n : ℝ) * Real.log sc.Y
    · linarith
    · push_neg at h0; linarith
  · exact (pow_le_pow_right₀ w650868 (by norm_num)).trans w854617
  · exact w690640.trans (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))
  ·
    intro α
    have w236722 : sc.T ^ c' ≤ (4 : ℝ) ^ sc.n := by
      refine w800468 w404670 (by norm_num) c' sc.n ?_
      linarith [mul_le_mul_of_nonneg_left w687364 w911698, mul_nonneg w911698 w262360,
        mul_le_mul_of_nonneg_left w455866 w143865]
    calc (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ 5 ^ sc.n * 4 ^ sc.n :=
          mul_le_mul_of_nonneg_left w236722 (by positivity)
      _ = 20 ^ sc.n := by rw [← mul_pow]; norm_num
      _ ≤ 32 ^ sc.n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = 2 ^ (5 * sc.n) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ f α := pow_le_pow_right₀ (by norm_num) (w082648 α)
      _ = ((2 ^ f α : ℕ) : ℝ) := by push_cast; ring
  ·
    intro α
    have h4 : (h * sc.T) ^ (2 * c') ≤ (4 : ℝ) ^ sc.n := by
      refine w800468 (by positivity) (by norm_num) (2 * c') sc.n ?_
      push_cast
      linarith [mul_le_mul_of_nonneg_left w455866 w143865, mul_nonneg w911698 w262360]
    calc ((2 ^ f α : ℕ) : ℝ) * (h * sc.T) ^ (2 * c') ≤ 2 ^ f α * 4 ^ sc.n := by
          push_cast; exact mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 ^ (f α + 2 * sc.n) := by rw [pow_add, pow_mul]; norm_num
      _ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) (hf2 α)
      _ = ((2 ^ e : ℕ) : ℝ) := by push_cast; ring
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ w650868) w515400
  ·
    calc Θ ^ 3 * Real.sqrt N ≤ u * u :=
          mul_le_mul (w116539 3 (by norm_num)) hsN (Real.sqrt_nonneg _) hu0.le
      _ = u ^ 2 := by ring
      _ ≤ sc.T := w524774
  ·
    have w575570 : D ≤ h * u := w398151.trans (mul_le_mul_of_nonneg_left w546130 w767044.le)
    have w393929 : (N : ℝ) * D ≤ u ^ 2 * (h * u) := mul_le_mul hN2 w575570 hD0 (by positivity)
    have hu3 : (1 : ℝ) ≤ u ^ 3 := one_le_pow₀ hu1
    have w265392 : u ^ 4 ≤ u ^ 4000 := pow_le_pow_right₀ hu1 (by norm_num)
    have w106568 : u ^ 3 + 1 ≤ u ^ 4000 := by
      linarith [mul_le_mul_of_nonneg_right w850548 (by positivity : (0 : ℝ) ≤ u ^ 3)]
    rw [w000959]
    linarith [mul_le_mul_of_nonneg_left w106568 w767044.le]
  ·
    have w029408 : o ≤ u⁻¹ ^ 2000 := by
      rw [inv_pow, ← w454894, Real.sqrt_eq_rpow, ← Real.rpow_neg w404670.le]; exact w939206
    have w566417 : Real.sqrt N * o ≤ u * u⁻¹ ^ 2000 := mul_le_mul hsN w029408 w116903 hu0.le
    have hw : u * u⁻¹ ^ 2000 = u⁻¹ ^ 1999 := by
      rw [show u * u⁻¹ ^ 2000 = u⁻¹ ^ 1999 * (u * u⁻¹) by ring, mul_inv_cancel₀ hu0.ne', mul_one]
    have w485079 : u⁻¹ ≤ (Θ ^ 10)⁻¹ := inv_anti₀ (pow_pos w423507 10) (w116539 10 (by norm_num))
    have p1 : u⁻¹ ^ 1999 ≤ u⁻¹ ^ 2 := pow_le_pow_of_le_one w961853.le (by linarith) (by norm_num)
    have p2 : u⁻¹ ^ 4000 ≤ u⁻¹ ^ 2 := pow_le_pow_of_le_one w961853.le (by linarith) (by norm_num)
    have w042049 : u⁻¹ ^ 2 ≤ u⁻¹ * (1 / 100) := by rw [sq]; exact mul_le_mul_of_nonneg_left hv1 w961853.le
    rw [hTi]
    linarith
  · linarith [s.step.w536597]
  ·
    have w630804 : Real.sqrt (Fintype.card σ : ℝ) ≤ Θ / 10 := by
      have h1 : Real.sqrt (Fintype.card σ : ℝ) ≤ Real.sqrt Θ := Real.sqrt_le_sqrt w812362
      have h2 := Real.mul_self_sqrt w423507.le
      have h3 := Real.sqrt_nonneg Θ
      nlinarith [sq_nonneg (Real.sqrt Θ - 10)]
    have hcast : Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) =
        Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt N := by
      push_cast; exact Real.sqrt_mul (Nat.cast_nonneg _) _
    rw [hcast]
    have hs0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    have w455541 : 0 ≤ Θ ^ 11 := by positivity
    have w456038 : Θ ^ 11 * (Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt N) * Real.log sc.T ≤
        Θ ^ 11 * (Θ / 10 * Real.sqrt N) * Θ := by
      apply mul_le_mul _ w154330 w565757 (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w630804 hs0) w455541
    have w475049 : 100 * Θ ^ 3 ≤ Θ ^ 13 := by
      have : 100 ≤ Θ ^ 10 := w285456.trans (le_self_pow₀ w650868 (by norm_num))
      linarith [mul_le_mul_of_nonneg_left this (pow_pos w423507 3).le, show Θ ^ 13 = Θ ^ 3 * Θ ^ 10 by ring]
    linarith [mul_le_mul_of_nonneg_right w475049 hs0, mul_nonneg (pow_pos w423507 13).le hs0]
  ·
    have w609077 : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) = f α * Real.log 2 := by
      intro α; push_cast; exact Real.log_pow _ _
    have w220495 : ∀ α, h * (W α * ((e : ℝ) - f α)) * Real.log 2 -
        h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n ≤
        h * W α * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) -
          (2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) := by
      intro α
      rw [w609077]
      have w759487 : h * W α * ((e : ℝ) * Real.log 2 - f α * Real.log 2 -
          (2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) -
          (h * (W α * ((e : ℝ) - f α)) * Real.log 2 -
            h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n) =
          h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * (sc.n - W α) := by ring
      have hnn : 0 ≤ h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * (sc.n - W α) :=
        mul_nonneg (mul_nonneg w767044.le (mul_nonneg (by positivity) w262360)) (sub_nonneg.2 (hW α).2)
      linarith
    have key : h * (∑ α, W α * ((e : ℝ) - f α)) * Real.log 2 -
        (Fintype.card σ : ℝ) * (h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n) ≤
        ∑ α, h * W α * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) -
          (2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) := by
      calc _ = ∑ α, (h * (W α * ((e : ℝ) - f α)) * Real.log 2 -
            h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum fun α _ => w220495 α
    have hK := mul_le_mul_of_nonneg_left key w595136
    have w693028 : ((Fintype.card σ * N : ℕ) : ℝ) = (Fintype.card σ : ℝ) * N := by push_cast; ring
    rw [w693028]
    have w291766 : 0 < w743383 := by linarith [s.w625377]
    have w527486 : η ≤ (w743383 ^ 2)⁻¹ := by
      have := s.w551512
      simp only [Nat.cast_ofNat] at this
      rwa [Real.rpow_neg w291766.le, Real.rpow_two] at this
    have w076856 : 0 ≤ (e : ℝ) * Real.log 2 := by linarith
    have w592360 : ((e : ℝ) * Real.log 2) ^ 2 ≤ w743383 ^ 2 := pow_le_pow_left₀ w076856 w675488 2
    have w661533 : η * ((e : ℝ) * Real.log 2) ^ 2 ≤ 1 := by
      calc η * ((e : ℝ) * Real.log 2) ^ 2 ≤ (w743383 ^ 2)⁻¹ * w743383 ^ 2 :=
            mul_le_mul w527486 w592360 (sq_nonneg _) (inv_nonneg.2 (sq_nonneg _))
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 w291766.ne')
    have w132843 : 1 ≤ (sc.n : ℝ) * sc.n := one_le_mul_of_one_le_of_one_le hn1 hn1
    have hP0 : 0 ≤ (Fintype.card σ : ℝ) * N * h := mul_nonneg (mul_nonneg (by positivity) w595136) w767044.le
    have hA : (Fintype.card σ : ℝ) * N * h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T) * sc.n) ≤
        (Fintype.card σ : ℝ) * N * h * (sc.n * sc.n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w916902 w143865) hP0
    have hB : (Fintype.card σ : ℝ) * N * h * (η * ((e : ℝ) * Real.log 2) ^ 2 * sc.n) ≤
        (Fintype.card σ : ℝ) * N * h * (sc.n * sc.n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (w661533.trans hn1) w143865) hP0
    have w754179 : 10 / ((e : ℝ) * Real.log 2) ≤ sc.n * sc.n := by
      rw [div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_right w132843 w076856]
    have hC : (Fintype.card σ : ℝ) * N * h * (10 / ((e : ℝ) * Real.log 2)) ≤
        (Fintype.card σ : ℝ) * N * h * (sc.n * sc.n) := mul_le_mul_of_nonneg_left w754179 hP0
    have hMN : 1 ≤ (Fintype.card σ : ℝ) * N * (sc.n * sc.n) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 hN1) w132843
    have hD := mul_le_mul_of_nonneg_left hMN w767044.le
    have hE : 0 ≤ (Fintype.card σ : ℝ) * N * h * (ε * sc.n * ((e : ℝ) * Real.log 2) ^ 2) :=
      mul_nonneg hP0 (mul_nonneg (mul_nonneg hε0 w143865) (sq_nonneg _))
    linarith [hK, hA, hB, hC, hD, hE]
  ·
    have w594750 : sc.T ^ (-(9 / 10 : ℝ)) = u⁻¹ ^ 3600 := by
      rw [Real.rpow_neg w404670.le, inv_pow]; congr 1; rw [w589757]; congr 1; norm_num
    have w791868 : 2 / sc.T = 2 * u⁻¹ ^ 4000 := by rw [div_eq_mul_inv, w000959, inv_pow]
    have q : u⁻¹ ^ 4000 = u⁻¹ ^ 3600 * u⁻¹ ^ 400 := by rw [← pow_add]
    have w105579 : u⁻¹ ^ 400 ≤ u⁻¹ := pow_le_of_le_one w961853.le (by linarith) (by norm_num)
    have w358612 := mul_le_mul_of_nonneg_left (w105579.trans hv1) (pow_nonneg w961853.le 3600)
    rw [hTi, w791868, w594750, q]
    linarith [pow_nonneg w961853.le 3600]
  ·
    have w749456 : sc.T ^ (-(1 / 4 : ℝ)) = u⁻¹ ^ 1000 := by
      rw [Real.rpow_neg w404670.le, inv_pow]; congr 1; rw [w589757]; congr 1; norm_num
    have w289208 : Θ⁻¹ ≤ η := (inv_le_comm₀ w458178 w423507).1 s.step.eta
    have r1 : u⁻¹ ^ 1000 ≤ (Θ ^ 11)⁻¹ :=
      (pow_le_of_le_one w961853.le (by linarith) (by norm_num)).trans
        (inv_anti₀ (pow_pos w423507 11) (w116539 11 (by norm_num)))
    have w341140 : Θ ^ 10 * (Θ ^ 11)⁻¹ = Θ⁻¹ := by
      rw [show Θ ^ 11 = Θ ^ 10 * Θ by ring, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero 10 w423507.ne'), one_mul]
    have r2 : Θ ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) ≤ Θ⁻¹ := by
      rw [w749456, ← w341140]; exact mul_le_mul_of_nonneg_left r1 (by positivity)
    linarith

end w920300.v468098.w167928.w409622
