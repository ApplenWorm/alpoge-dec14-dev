module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M86618

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w952985

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.Filter w920300.v193216

open Classical

theorem w896474 {a T : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : n ≠ 0) (h : a ^ n ≤ T) :
    a ≤ T ^ ((n : ℝ)⁻¹) := by
  calc a = (a ^ n) ^ ((n : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast ha hn).symm
    _ ≤ T ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg ha n) h (by positivity)

theorem w190422 (w825489 w908345 : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (Θ : ℝ) (sc : w816080) (h η ε₁ : ℝ) (r κ w043592 M : ℕ),
    v274379 c Θ sc h η M → M = w043592 * κ * (r + 1) → 1 ≤ r → 1 ≤ w043592 → 0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ →
    κ = ⌈ε₁⁻¹ ^ 2⌉₊ → sc.T ^ c ≤ h →
    (r : ℝ) ≤ max Θ w825489 ∧ (κ : ℝ) ≤ max Θ w825489 ∧ ε₁⁻¹ ≤ max Θ w825489 ∧ Real.log sc.Y ≤ max Θ w825489 ∧ 100 ≤ max Θ w825489 ∧
      (w825489 : ℝ) ≤ max Θ w825489 ∧ max Θ w825489 ^ w908345 ≤ sc.T ∧
      (∃ R : ℕ, 2 / 5 * h * max Θ w825489 ^ w825489 ≤ R ∧ (R : ℝ) ≤ 2 / 5 * h * sc.T) ∧
      (r : ℝ) ≤ sc.T ∧ (w043592 : ℝ) ≤ sc.T ∧ 1 ≤ κ ∧
      2 * ((r : ℝ) + ((0 : ℝ≥0) : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ) ∧ (M : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
  refine ⟨(w825489 + 1) * (w908345 + w825489 + 1) + 3001, fun c hc Θ sc h η ε₁ r κ w043592 M hS hM hr w396298 hε0 w316566 w886349 hκ hh => ?_⟩
  have hΘ : (100 : ℝ) ≤ Θ := hS.ge
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w017821 : Θ ^ c ≤ sc.T := hS.pow_le
  have w327218 : ∀ n : ℕ, n ≤ c → Θ ^ n ≤ sc.T := fun n hn => (pow_le_pow_right₀ w650868 hn).trans w017821
  have w857782 : (1 : ℝ) ≤ sc.T := (one_le_pow₀ w650868).trans w017821
  have w671688 : Θ ≤ sc.T := by simpa using w327218 1 (by omega)
  have w414016 : sc.T ≤ sc.T ^ c := le_self_pow₀ w857782 (by omega)
  have w646872 : sc.T ≤ h := w414016.trans hh
  have w767044 : 0 ≤ h := by linarith
  have w754179 : (10 : ℝ) ≤ ε₁⁻¹ := by
    have := one_div_le_one_div_of_le hε0 w316566
    simpa using this
  have w169478 : 1 ≤ κ := by
    rw [hκ]
    exact Nat.ceil_pos.mpr (pow_pos (by linarith) 2)
  have w910543 : 0 < w043592 * κ := Nat.mul_pos (by omega) (by omega)
  have w457838 : κ ≤ M := by
    rw [hM]
    calc κ ≤ w043592 * κ := Nat.le_mul_of_pos_left κ (by omega)
      _ ≤ w043592 * κ * (r + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hrM : r + 1 ≤ M := by
    rw [hM]
    exact Nat.le_mul_of_pos_left (r + 1) w910543
  have w715728 : w043592 ≤ M := by
    rw [hM]
    calc w043592 ≤ w043592 * κ := Nat.le_mul_of_pos_right w043592 (by omega)
      _ ≤ w043592 * κ * (r + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have w812362 : (M : ℝ) ≤ Θ := hS.names
  have w156941 : (r : ℝ) ≤ Θ := le_trans (by exact_mod_cast (show r ≤ M by omega)) w812362
  have w263410 : (κ : ℝ) ≤ Θ := le_trans (by exact_mod_cast w457838) w812362
  have w075696 : (w043592 : ℝ) ≤ Θ := le_trans (by exact_mod_cast w715728) w812362
  have w947546 : Θ ≤ max Θ (w825489 : ℝ) := le_max_left _ _
  have w706780 : (w825489 : ℝ) ≤ max Θ (w825489 : ℝ) := le_max_right _ _
  have w684310 : 0 ≤ max Θ (w825489 : ℝ) := by linarith
  have w615043 : (w825489 : ℝ) ≤ Θ ^ (w825489 + 1) := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) (w825489 + 1)
    rw [show (1 : ℝ) + (Θ - 1) = Θ by ring] at h1
    push_cast at h1
    have h2 : (0 : ℝ) ≤ (w825489 : ℝ) := Nat.cast_nonneg w825489
    nlinarith
  have w963039 : Θ ≤ Θ ^ (w825489 + 1) := by simpa using pow_le_pow_right₀ w650868 (show 1 ≤ w825489 + 1 by omega)
  have w082824 : max Θ (w825489 : ℝ) ≤ Θ ^ (w825489 + 1) := max_le w963039 w615043
  have w420389 : ∀ n : ℕ, n ≤ w908345 + w825489 + 1 → max Θ (w825489 : ℝ) ^ n ≤ sc.T := fun n hn => by
    calc max Θ (w825489 : ℝ) ^ n ≤ (Θ ^ (w825489 + 1)) ^ n := pow_le_pow_left₀ w684310 w082824 n
      _ = Θ ^ ((w825489 + 1) * n) := by rw [← pow_mul]
      _ ≤ sc.T := w327218 _ (le_trans (Nat.mul_le_mul_left _ hn) (by omega))
  have w463900 : Real.log sc.Y ≤ max Θ (w825489 : ℝ) := by
    by_cases hY : Real.log sc.Y ≤ 0
    · linarith
    · have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hS.w917391
      have := hS.w370372
      nlinarith
  have w944431 : 2 * max Θ (w825489 : ℝ) ^ w825489 ≤ sc.T := by
    calc 2 * max Θ (w825489 : ℝ) ^ w825489 ≤ max Θ (w825489 : ℝ) * max Θ (w825489 : ℝ) ^ w825489 := by gcongr; linarith
      _ = max Θ (w825489 : ℝ) ^ (w825489 + 1) := by ring
      _ ≤ sc.T := w420389 _ (by omega)
  have hR : ∃ R : ℕ, 2 / 5 * h * max Θ (w825489 : ℝ) ^ w825489 ≤ R ∧ (R : ℝ) ≤ 2 / 5 * h * sc.T := by
    have hp0 : 0 ≤ 2 / 5 * h * max Θ (w825489 : ℝ) ^ w825489 := by
      have := pow_nonneg w684310 w825489
      positivity
    refine ⟨⌈2 / 5 * h * max Θ (w825489 : ℝ) ^ w825489⌉₊, Nat.le_ceil _, ?_⟩
    have hc' := Nat.ceil_lt_add_one hp0
    have e1 := mul_le_mul_of_nonneg_left (show max Θ (w825489 : ℝ) ^ w825489 ≤ sc.T / 2 by linarith) w767044
    have e2 : 100 * 100 ≤ h * sc.T := mul_le_mul (by linarith) (by linarith) (by norm_num) w767044
    nlinarith
  have w321437 : (Θ ^ 2) ^ 100 ≤ sc.T := by rw [← pow_mul]; exact w327218 _ (by omega)
  have w192644 : (Θ ^ 3) ^ 1000 ≤ sc.T := by rw [← pow_mul]; exact w327218 _ (by omega)
  have w267994 := w896474 (by positivity) (by norm_num) w321437
  have w123738 := w896474 (by positivity) (by norm_num) w192644
  push_cast at w267994 w123738
  refine ⟨w156941.trans w947546, w263410.trans w947546, w886349.trans w947546, w463900, hΘ.trans w947546, w706780, w420389 w908345 (by omega), hR,
    w156941.trans w671688, w075696.trans w671688, w169478, ?_, ?_⟩
  · simp only [NNReal.coe_zero, add_zero]
    rw [show (1 / 100 : ℝ) = (100 : ℝ)⁻¹ by norm_num]
    nlinarith
  · rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num]
    have w660882 : 2 * Θ ≤ Θ * Θ := by nlinarith
    have w646646 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    calc (M : ℝ) * (2 * Θ) ≤ Θ * (Θ * Θ) := mul_le_mul w812362 w660882 (by linarith) (by linarith)
      _ = Θ ^ 3 := by ring
      _ ≤ sc.T ^ (1000 : ℝ)⁻¹ := w123738

end w920300.v599355.w952985
