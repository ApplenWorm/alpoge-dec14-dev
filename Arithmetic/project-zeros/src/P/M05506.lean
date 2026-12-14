module

public import P.M00699
public import P.M22552

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928.w202097

open w883580

theorem w384010 {T : ℝ} (hT : 0 ≤ T) (k : ℕ) (a : ℝ) (ha : a = (k : ℝ) / 10 ^ 5) :
    T ^ a = (T ^ (1 / 10 ^ 5 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT, ha]
  congr 1
  ring

set_option maxHeartbeats 800000 in
theorem w591917 : ∀ c' : ℕ, ∃ w269188 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ,
    ∀ {B x w743383 Θ : ℝ} {sc : w816080} {h η : ℝ} {σ : Type} [Fintype σ] [Nonempty σ] {e ex N : ℕ}
      {D o ε Λ : ℝ} {W : σ → ℝ},
    1 ≤ x → w456370 ce c C₀ B x w743383 Θ sc h η (2 * Fintype.card σ) → 0 ≤ D → D ≤ h * Θ → 0 ≤ o →
    o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 / 2 → 0 ≤ Λ → Λ ≤ Θ → ex ≤ e →
    3 * sc.n * Real.log sc.Y ≤ ex * Real.log 2 → (e : ℝ) * Real.log 2 ≤ w743383 → Θ ^ 25 ≤ N →
    (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (∀ i, 0 ≤ W i ∧ W i ≤ sc.n) →
    w743383 ≤ sc.T / 4 ∧ (5 * sc.n : ℝ) * Real.log 2 ≤ sc.T / 4 ∧ 100 ≤ (e : ℝ) * Real.log 2 ∧ sc.n * Real.log sc.Y ≤ e * Real.log 2 ∧
      Θ ^ 20 ≤ N ∧ (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) ∧
      (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ ((2 ^ (5 * sc.n) : ℕ) : ℝ) ∧
      ((2 ^ (5 * sc.n) : ℕ) : ℝ) * (h * sc.T) ^ (2 * c') ≤ ((2 ^ e : ℕ) : ℝ) ∧
      1 ≤ Θ ^ 3 * Real.sqrt N ∧ Θ ^ 3 * Real.sqrt N ≤ sc.T ∧ N * D + h ≤ h * sc.T ∧
      Real.sqrt N * o + 1 / sc.T ≤ (Θ ^ 10)⁻¹ ∧ ε + η ≤ 1 ∧ 1 ≤ h * sc.T ∧
      2 * (Θ ^ 3 * Real.sqrt N) + Θ ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * Real.log sc.T ≤ sc.T ∧
      (N * D + h) - N * ∑ i, h * W i *
          ((e : ℝ) * Real.log 2 - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * c' + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * h *
          (20 * (ε + η) * sc.n * ((e : ℝ) * Real.log 2) ^ 2 + 10 / ((e : ℝ) * Real.log 2)) ≤
        h * sc.T ^ 2 / 10 ^ 9 ∧
      2 * N * ∑ _i : σ, Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      N * Λ + 2 * Θ ^ 10 ≤ Θ ^ 11 * N ∧
      2 * (Θ ^ 3 * Real.sqrt N) + Θ ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * Real.log sc.T +
          sc.T⁻¹ ≤ Θ ^ 13 * Real.sqrt N ∧
      (N * D + h) - N * ∑ i, h * W i *
          ((e : ℝ) * Real.log 2 - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * c' + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * h *
          (20 * (ε + η) * sc.n * ((e : ℝ) * Real.log 2) ^ 2 + 10 / ((e : ℝ) * Real.log 2)) +
        sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤
        N * (D - h * (∑ i, W i) * e * Real.log 2) +
          C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2) ∧
      (Real.sqrt N * o + 1 / sc.T) + 2 / sc.T + 2 * sc.T⁻¹ ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) := by
  intro c'
  obtain ⟨w269188, hce⟩ := w707852 20
  refine ⟨w269188, 20, 1000, by norm_num, fun ce w172688 => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hce ce w172688
  refine ⟨max c₁ (2 * c' + 1), ?_⟩
  intro B x w743383 Θ sc h η σ _ _ e ex N D o ε Λ W hx hS hD0 w348618 w116903 hole hε0 w638862 w437587 w398075 hex w981415 he w854617 w690640 hW
  obtain ⟨-, -, w112154, w908082, w726002, -, -, -, w025557, w807069⟩ :=
    hc₁ hx (hS.mono hx (le_max_left _ _) le_rfl le_rfl)
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w735590 : (0 : ℝ) < sc.T := by linarith
  have w404670 : (0 : ℝ) ≤ sc.T := w735590.le
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ w857782).trans w807069
  have w767044 : (0 : ℝ) < h := by linarith
  have w285456 : (100 : ℝ) ≤ Θ := hS.step.ge
  have w423507 : (0 : ℝ) ≤ Θ := by linarith
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w304192 : (100 : ℝ) ≤ w743383 := hS.w625377
  have w101576 : w743383 ≤ Θ := hS.w183412
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hS.step.w917391
  have w143865 : (0 : ℝ) ≤ sc.n := by linarith
  have w578897 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have w532320 : (0 : ℝ) ≤ Fintype.card σ := by linarith
  have w384567 : 2 * (Fintype.card σ : ℝ) ≤ Θ := by
    have := hS.step.names
    push_cast at this
    linarith
  have w458178 : 0 < η := hS.w890138
  have w387727 : η ≤ 1 / 10000 := hS.step.w536597
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have w311977 : Real.log (h * sc.T) = Real.log h + Real.log sc.T := Real.log_mul w767044.ne' w735590.ne'
  have w662980 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w045678 : 0 ≤ Real.log h := Real.log_nonneg w420040
  have w108647 : Real.log (h * sc.T) ≤ w743383 := hS.hT
  have w055743 : 0 ≤ Real.log (h * sc.T) := by rw [w311977]; linarith
  have hc : (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n := by
    have h2 : (2 * (c' : ℝ) + 1) ≤ ((max c₁ (2 * c' + 1) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right c₁ (2 * c' + 1)
    exact (mul_le_mul_of_nonneg_right h2 w055743).trans hS.w731378
  have w992106 : 0 ≤ (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) := mul_nonneg (by positivity) w055743
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = sc.T ^ (1 / 10 ^ 5 : ℝ) := ⟨_, rfl⟩
  rw [← hq] at w025557
  have w462571 : ∀ (k : ℕ) (a : ℝ), a = (k : ℝ) / 10 ^ 5 → sc.T ^ a = q ^ k := fun k a ha => by
    rw [hq]; exact w384010 w404670 k a ha
  have w190203 : 0 ≤ q := by rw [hq]; exact Real.rpow_nonneg w404670 _
  have w097701 : sc.T = q ^ 100000 := by
    rw [← w462571 100000 1 (by norm_num), Real.rpow_one]
  have w353008 : (10 : ℝ) ^ 40 ≤ q := by
    calc (10 : ℝ) ^ 40 = 100 ^ 20 := by norm_num
      _ ≤ Θ ^ 20 := pow_le_pow_left₀ (by norm_num) w285456 20
      _ ≤ q := w025557
  have w094685 : (1 : ℝ) ≤ q := le_trans (by norm_num) w353008
  have w480655 : (0 : ℝ) < q := by linarith
  have w273856 : ∀ i j : ℕ, i ≤ j → q ^ i ≤ q ^ j := fun i j hij => pow_le_pow_right₀ w094685 hij
  have w048194 : ∀ i j : ℕ, i ≤ j → Θ ^ i ≤ Θ ^ j := fun i j hij => pow_le_pow_right₀ w650868 hij
  have w679150 : q ≤ sc.T := by rw [w097701]; exact le_self_pow₀ w094685 (by norm_num)
  have w550099 : ∀ i : ℕ, i ≤ 20 → Θ ^ i ≤ q := fun i hi => (w048194 i 20 hi).trans w025557
  have w315786 : Θ ≤ q := by simpa using w550099 1 (by norm_num)
  have hN1 : (1 : ℝ) ≤ N := (one_le_pow₀ w650868).trans w854617
  have w854262 : (N : ℝ) ≤ q ^ 50 := w690640.trans (le_of_eq (w462571 50 (1 / 2000) (by norm_num)))
  have w800707 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have w515400 : (1 : ℝ) ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt hN1
  have w871363 : Real.sqrt N ≤ q ^ 25 := by
    calc Real.sqrt N ≤ Real.sqrt ((q ^ 25) ^ 2) := Real.sqrt_le_sqrt (by convert w854262 using 1; ring)
      _ = q ^ 25 := Real.sqrt_sq (pow_nonneg w190203 _)
  have w667311 := Real.log_two_gt_d9
  have w437485 := Real.log_two_lt_d9
  have hTY : sc.T ≤ sc.Y := w112154.trans (w908082.trans w726002)
  have hY : (2 : ℝ) ^ 25 ≤ sc.Y := by
    have : (2 : ℝ) ^ 25 ≤ q := le_trans (by norm_num) w353008
    linarith
  have w108215 : 25 * Real.log 2 ≤ Real.log sc.Y := by
    have := Real.log_le_log (by norm_num) hY
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have w618199 : (sc.n : ℝ) * Real.log sc.Y ≤ w743383 := hS.w370372
  have w547004 : (sc.n : ℝ) * (25 * Real.log 2) ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left w108215 w143865
  have w075696 : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.log sc.Y by linarith) w143865
    linarith
  have w822857 : (ex : ℝ) * Real.log 2 ≤ e * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hex) (by linarith)
  have hE : (100 : ℝ) ≤ e * Real.log 2 := by
    have := mul_le_mul_of_nonneg_right hn2 (show (0 : ℝ) ≤ Real.log 2 by linarith)
    linarith
  have w076856 : (0 : ℝ) ≤ e * Real.log 2 := by linarith
  have w592360 : (e : ℝ) * Real.log 2 ≤ Θ := he.trans w101576
  have w970321 : (75 * sc.n : ℝ) * Real.log 2 ≤ e * Real.log 2 := by linarith
  have h7 : 7 * sc.n ≤ e := by
    have : (75 * sc.n : ℝ) ≤ e := le_of_mul_le_mul_right w970321 (by linarith)
    have : (7 * sc.n : ℝ) ≤ e := by linarith
    exact_mod_cast this
  have w661533 : η * ((e : ℝ) * Real.log 2) ^ 2 ≤ 1 := by
    have w018422 := hS.w551512
    rw [Real.rpow_neg (by linarith), Real.rpow_natCast] at w018422
    have w238992 : ((e : ℝ) * Real.log 2) ^ 2 ≤ w743383 ^ 20 :=
      (pow_le_pow_left₀ w076856 he 2).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
    calc η * ((e : ℝ) * Real.log 2) ^ 2 ≤ (w743383 ^ 20)⁻¹ * w743383 ^ 20 :=
          mul_le_mul w018422 w238992 (sq_nonneg _) (inv_nonneg.2 (pow_nonneg (by linarith) _))
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero _ (show (0 : ℝ) < w743383 by linarith).ne')
  have w833826 : Real.log sc.T ≤ Θ := by rw [w311977] at w108647; linarith
  have w897324 : 4 * Θ ≤ sc.T := by
    have : Θ ^ 2 ≤ q := w550099 2 (by norm_num)
    have := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ Θ by linarith) w423507
    linarith
  have hsum : ∀ X : ℝ, ∑ i, h * W i * X = h * (∑ i, W i) * X := fun X => by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have w971351 : 0 ≤ ∑ i, W i := Finset.sum_nonneg fun i _ => (hW i).1
  have w553385 : ∑ i, W i ≤ (Fintype.card σ : ℝ) * sc.n := by
    calc ∑ i, W i ≤ ∑ _i : σ, (sc.n : ℝ) := Finset.sum_le_sum fun i _ => (hW i).2
      _ = (Fintype.card σ : ℝ) * sc.n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hA : Real.log ((2 : ℝ) ^ (5 * sc.n)) = 5 * sc.n * Real.log 2 := by
    rw [Real.log_pow]; push_cast; ring
  have w914168 : 5 * (sc.n : ℝ) * Real.log 2 + (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) ≤ 5 * sc.n := by
    have := mul_le_mul_of_nonneg_left w437485.le w143865
    linarith
  have hQ : (N : ℝ) * h * ((∑ i, W i) * (5 * (sc.n : ℝ) * Real.log 2 + (2 * (c' : ℝ) + 1) * Real.log (h * sc.T))) ≤
      (N : ℝ) * h * (((Fintype.card σ : ℝ) * sc.n) * (5 * sc.n)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul w553385 w914168 (add_nonneg (mul_nonneg (by positivity) (by linarith)) w992106)
      (by positivity)) (mul_nonneg w595136 w767044.le)
  have hcard : (((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ) ≤ Θ * N := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) w595136
  have w996282 : Real.sqrt Θ ≤ Θ / 10 := by
    rw [show Θ / 10 = Real.sqrt ((Θ / 10) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    have w715732 : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right w285456 w423507
    exact Real.sqrt_le_sqrt (by rw [div_pow, show (10 : ℝ) ^ 2 = 100 by norm_num]; linarith)
  have w977415 : Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) ≤ Θ / 10 * Real.sqrt N := by
    calc Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) ≤ Real.sqrt (Θ * N) := Real.sqrt_le_sqrt hcard
      _ = Real.sqrt Θ * Real.sqrt N := Real.sqrt_mul w423507 _
      _ ≤ Θ / 10 * Real.sqrt N := mul_le_mul_of_nonneg_right w996282 w800707
  have hX : Θ ^ 11 * Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) * Real.log sc.T ≤
      Θ ^ 13 * Real.sqrt N / 10 := by
    calc Θ ^ 11 * Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) * Real.log sc.T
        ≤ Θ ^ 11 * (Θ / 10 * Real.sqrt N) * Θ :=
          mul_le_mul (mul_le_mul_of_nonneg_left w977415 (pow_nonneg w423507 _)) w833826 w662980
            (mul_nonneg (pow_nonneg w423507 _) (mul_nonneg (by linarith) w800707))
      _ = Θ ^ 13 * Real.sqrt N / 10 := by ring
  have w538866 : 0 ≤ Θ ^ 13 * Real.sqrt N := mul_nonneg (pow_nonneg w423507 _) w800707
  have w637669 : 20 * (Θ ^ 3 * Real.sqrt N) ≤ Θ ^ 13 * Real.sqrt N := by
    have w739633 : (20 : ℝ) ≤ Θ ^ 10 := by
      have := w048194 1 10 (by norm_num); simp only [pow_one] at this; linarith
    have := mul_le_mul_of_nonneg_right w739633 (mul_nonneg (pow_nonneg w423507 3) w800707)
    linarith
  have w876480 : Θ ^ 13 * Real.sqrt N ≤ q * q ^ 25 := mul_le_mul (w550099 13 (by norm_num)) w871363 w800707 w190203
  have w294159 : sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ h := by
    have hl : Real.log (h * sc.T ^ 2) ≤ sc.T := by
      rw [Real.log_mul w767044.ne' (pow_pos w735590 2).ne', Real.log_pow]
      push_cast
      rw [w311977] at w108647
      linarith
    calc sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 6 * sc.T := mul_le_mul_of_nonneg_left hl (pow_nonneg w404670 6)
      _ = sc.T ^ 7 := by ring
      _ ≤ sc.T ^ 20 := pow_le_pow_right₀ w857782 (by norm_num)
      _ ≤ h := w807069
  refine ⟨?_, ?_, hE, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    linarith
  ·
    have := mul_le_mul_of_nonneg_left (show 5 * Real.log 2 ≤ Real.log sc.Y by linarith) w143865
    linarith
  ·
    have : 0 ≤ (sc.n : ℝ) * Real.log sc.Y := mul_nonneg w143865 (by linarith)
    linarith
  ·
    exact (w048194 20 25 (by norm_num)).trans w854617
  ·
    rw [w462571 10000 (1 / 10) (by norm_num)]
    exact w854262.trans (w273856 50 10000 (by norm_num))
  ·
    have w414016 : Real.log sc.T ≤ Real.log (h * sc.T) := by rw [w311977]; linarith
    have w463900 : (c' : ℝ) * Real.log sc.T ≤ sc.n * 1 := by
      have : (c' : ℝ) ≤ 2 * c' + 1 := by linarith [(Nat.cast_nonneg c' : (0 : ℝ) ≤ c')]
      have := mul_le_mul this w414016 w662980 (by positivity)
      linarith
    have w236722 : sc.T ^ c' ≤ Real.exp 1 ^ sc.n := by
      rw [← Real.log_le_log_iff (pow_pos w735590 _) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
      exact w463900
    have he1 : Real.exp 1 ≤ 32 / 5 := by linarith [Real.exp_one_lt_d9]
    push_cast
    calc (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ 5 ^ sc.n * (32 / 5) ^ sc.n :=
          mul_le_mul_of_nonneg_left (w236722.trans (pow_le_pow_left₀ (Real.exp_pos 1).le he1 _)) (by positivity)
      _ = 2 ^ (5 * sc.n) := by rw [← mul_pow, pow_mul]; norm_num
  ·
    have w463900 : ((2 * c' : ℕ) : ℝ) * Real.log (h * sc.T) ≤ sc.n * 1 := by
      push_cast
      linarith
    have w236722 : (h * sc.T) ^ (2 * c') ≤ Real.exp 1 ^ sc.n := by
      rw [← Real.log_le_log_iff (pow_pos (mul_pos w767044 w735590) _) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_exp]
      exact w463900
    have he1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    push_cast
    calc (2 : ℝ) ^ (5 * sc.n) * (h * sc.T) ^ (2 * c') ≤ 2 ^ (5 * sc.n) * 4 ^ sc.n :=
          mul_le_mul_of_nonneg_left (w236722.trans (pow_le_pow_left₀ (Real.exp_pos 1).le he1 _)) (by positivity)
      _ = 2 ^ (7 * sc.n) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
          congr 1
          ring
      _ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) h7
  ·
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ w650868) w515400
  ·
    calc Θ ^ 3 * Real.sqrt N ≤ q * q ^ 25 := mul_le_mul (w550099 3 (by norm_num)) w871363 w800707 w190203
      _ = q ^ 26 := by ring
      _ ≤ sc.T := by rw [w097701]; exact w273856 26 100000 (by norm_num)
  ·
    have hD' : D ≤ h * q := w348618.trans (mul_le_mul_of_nonneg_left w315786 w767044.le)
    have w393929 : (N : ℝ) * D ≤ q ^ 50 * (h * q) := mul_le_mul w854262 hD' hD0 (pow_nonneg w190203 _)
    have w899229 : (1 : ℝ) ≤ q ^ 51 := one_le_pow₀ w094685
    have w833991 : 2 * q ^ 51 ≤ q ^ 100000 := by
      calc 2 * q ^ 51 ≤ q * q ^ 51 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg w190203 _)
        _ = q ^ 52 := by ring
        _ ≤ q ^ 100000 := w273856 52 100000 (by norm_num)
    rw [w097701]
    calc (N : ℝ) * D + h ≤ q ^ 50 * (h * q) + h * q ^ 51 := add_le_add w393929 (le_mul_of_one_le_right w767044.le w899229)
      _ = h * (2 * q ^ 51) := by ring
      _ ≤ h * q ^ 100000 := mul_le_mul_of_nonneg_left w833991 w767044.le
  ·
    have ho' : o ≤ (q ^ 50000)⁻¹ := hole.trans (le_of_eq (by rw [Real.rpow_neg w404670, w462571 50000 (1 / 2) (by norm_num)]))
    have hA1 : q ^ 25 * (q ^ 50000)⁻¹ ≤ (2 * q)⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (pow_pos w480655 _) (by linarith)]
      calc q ^ 25 * (2 * q) = 2 * q ^ 26 := by ring
        _ ≤ q * q ^ 26 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg w190203 _)
        _ = q ^ 27 := by ring
        _ ≤ 1 * q ^ 50000 := by rw [one_mul]; exact w273856 27 50000 (by norm_num)
    have hB1 : (q ^ 100000)⁻¹ ≤ (2 * q)⁻¹ := inv_anti₀ (by linarith) (by
      calc 2 * q ≤ q * q := mul_le_mul_of_nonneg_right (by linarith) w190203
        _ = q ^ 2 := by ring
        _ ≤ q ^ 100000 := w273856 2 100000 (by norm_num))
    have hso : Real.sqrt N * o ≤ q ^ 25 * (q ^ 50000)⁻¹ := mul_le_mul w871363 ho' w116903 (pow_nonneg w190203 _)
    have w969836 : (2 * q)⁻¹ + (2 * q)⁻¹ = q⁻¹ := by
      rw [← two_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
    have w747603 : q⁻¹ ≤ (Θ ^ 10)⁻¹ := inv_anti₀ (pow_pos (by linarith) _) (w550099 10 (by norm_num))
    rw [one_div, w097701]
    linarith
  ·
    linarith
  ·
    exact one_le_mul_of_one_le_of_one_le w420040 w857782
  ·
    rw [Fintype.card_sum]
    have h3 : 3 * (q * q ^ 25) ≤ sc.T := by
      rw [w097701]
      calc 3 * (q * q ^ 25) ≤ q * (q * q ^ 25) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg w190203 (pow_nonneg w190203 _))
        _ = q ^ 27 := by ring
        _ ≤ q ^ 100000 := w273856 27 100000 (by norm_num)
    linarith
  ·
    have w805282 : (N : ℝ) * Θ ^ 4 ≤ q ^ 51 := by
      have := mul_le_mul w854262 (w550099 4 (by norm_num)) (pow_nonneg w423507 _) (pow_nonneg w190203 _)
      calc (N : ℝ) * Θ ^ 4 ≤ q ^ 50 * q := this
        _ = q ^ 51 := by ring
    have w905841 : (10 : ℝ) ^ 11 * q ^ 51 ≤ sc.T ^ 2 := by
      rw [w097701]
      calc (10 : ℝ) ^ 11 * q ^ 51 ≤ q * q ^ 51 :=
            mul_le_mul_of_nonneg_right (le_trans (by norm_num) w353008) (pow_nonneg w190203 _)
        _ = q ^ 52 := by ring
        _ ≤ (q ^ 100000) ^ 2 := by rw [← pow_mul]; exact w273856 _ _ (by norm_num)
    rw [hsum, Fintype.card_sum]
    push_cast
    rw [hA]
    exact w062424.w759621 hN1 w767044 w348618 w650868 w532320 w384567 w143865 w075696 w971351 hE w592360 hε0 w638862 w458178.le w387727 hQ w805282 w905841
  ·
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, w462571 100 (1 / 1000) (by norm_num)]
    push_cast
    rw [Real.log_pow]
    have w029414 : (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) ≤ q :=
      (mul_le_mul (by linarith) w592360 w076856 w423507).trans (by simpa [sq] using w550099 2 (by norm_num))
    have w624311 : (N : ℝ) * ((Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2)) ≤ q ^ 50 * q :=
      mul_le_mul w854262 w029414 (mul_nonneg w532320 w076856) (pow_nonneg w190203 _)
    have w833991 : 2 * (q ^ 50 * q) ≤ q ^ 100 := by
      calc 2 * (q ^ 50 * q) ≤ q * (q ^ 50 * q) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (pow_nonneg w190203 _) w190203)
        _ = q ^ 52 := by ring
        _ ≤ q ^ 100 := w273856 52 100 (by norm_num)
    linarith
  ·
    have g1 : (N : ℝ) * Λ ≤ N * Θ := mul_le_mul_of_nonneg_left w398075 w595136
    have g2 : 2 * Θ ^ 10 ≤ Θ * Θ ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg w423507 _)
    have w731638 : Θ ^ 11 ≤ Θ ^ 25 := w048194 11 25 (by norm_num)
    have w969539 : (N : ℝ) ≤ N * Θ := le_mul_of_one_le_right w595136 w650868
    have w120277 : 2 * Θ ≤ Θ ^ 11 := by
      have : Θ ^ 2 ≤ Θ ^ 11 := w048194 2 11 (by norm_num)
      have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ Θ by linarith) w423507
      linarith
    have w393090 : (N : ℝ) * (2 * Θ) ≤ N * Θ ^ 11 := mul_le_mul_of_nonneg_left w120277 w595136
    have w002667 : Θ * Θ ^ 10 = Θ ^ 11 := by ring
    linarith
  ·
    rw [Fintype.card_sum]
    have hTi : sc.T⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos w857782
    have w567975 : Θ ≤ Θ ^ 13 := by simpa using w048194 1 13 (by norm_num)
    have w876940 : Θ ^ 13 ≤ Θ ^ 13 * Real.sqrt N := le_mul_of_one_le_right (pow_nonneg w423507 _) w515400
    linarith
  ·
    rw [hsum, Fintype.card_sum]
    push_cast
    rw [hA]
    exact w062424.w001822 hN1 w767044 w578897 (by linarith) hε0 hE w661533 hQ w294159
  ·
    rw [Real.rpow_neg w404670, w462571 90000 (9 / 10) (by norm_num), one_div, div_eq_mul_inv]
    have h5 : 5 * (q ^ 100000)⁻¹ ≤ (q ^ 90000)⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (pow_pos w480655 _) (pow_pos w480655 _)]
      calc 5 * q ^ 90000 ≤ q * q ^ 90000 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg w190203 _)
        _ = q ^ 90001 := by ring
        _ ≤ 1 * q ^ 100000 := by rw [one_mul]; exact w273856 _ _ (by norm_num)
    have hTi : sc.T⁻¹ = (q ^ 100000)⁻¹ := by rw [w097701]
    linarith

end w920300.v468098.w167928.w202097
