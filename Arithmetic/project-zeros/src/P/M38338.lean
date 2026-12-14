module

public import P.M91130
public import P.M09247
public import P.M34069
public import P.M43701
public import P.M23067
public import P.M00916
public import P.M11926
public import P.M05341
public import P.M10658
public import P.M34013

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.v476997

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w648824 w920300.v599355 w920300.Filter

theorem w400769 (hH : w883580.w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : w883580.w178017) (sc : w816080) (h η ε Θ : ℝ) (m κ kl w202795 N R : ℕ) [NeZero N],
    w437033 ce C c B x sc h η ε Θ m κ kl w202795 N R →
    ∀ (W q q₁ : ℕ) [NeZero W] [NeZero q] [NeZero q₁], (W : ℝ) * sc.T ^ 10 ≤ N → (q : ℝ) * sc.T ^ 10 ≤ W →
      (q₁ : ℝ) * sc.T ^ 10 ≤ q → (16 / ε) ^ m * sc.T ^ c ≤ q₁ →
    ∀ (y : w889322 w (w502244.Box fun _ : w536022 κ m => N)) (R' D o U δ e₁ Λ e : ℝ),
      0 ≤ R' → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → R' + o ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      v542217 y R' D o → v974137 y (sc.T ^ (1 / 1000 : ℝ)) Λ e →
      w974681 sc (fun α : w536022 κ m => (w891380 η m α.2).w321324 h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : w536022 κ m, w551197 w sc W ((w929785 m η (-(kl : ℤ)) α.2).w321324 h η), (∀ α, w464626 (ζ α)) →
        Le w961946 y (w889322.v361912 fun α => (ζ α).tow889322) e₁) →
      v542217 (v243971 1 (fun _ : w536022 κ m => q) y) (R' + Θ ^ C) (D + sc.T ^ c) (o + sc.T ^ (-(49 / 50 : ℝ))) := by
  refine ⟨0, fun ce _ => ⟨4, 280, ?_⟩⟩
  intro C c hC hc B x w sc h η ε Θ m κ kl w202795 N R _ hS W q q₁ _ _ _ w556780 hqW w181936 hq₁ y R' D o U δ e₁ Λ e w513716 hD0
    w706330 ho w981542 hδ he₁ he hΛ w609081 w721042 w315701 w775088 w245098 w726839 w974735
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hS.w350050.1
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have w102513 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  have w216720 : (4 : ℝ) ≤ sc.T := le_trans (by norm_num) w102513
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) w216720
  have w502008 : (10 : ℝ) ^ (50 : ℕ) ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  clear hT
  have hΘ : (100 : ℝ) ≤ Θ := hS.w076532
  have w423507 : (0 : ℝ) ≤ Θ := by linarith
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w212805 : Θ ^ 5 ≤ sc.T := le_trans (pow_le_pow_right₀ w650868 (by omega)) hS.w817031
  have w472762 : 100 * Θ ^ 4 ≤ sc.T := by
    have h' : 100 * Θ ^ 4 ≤ Θ ^ 5 := by
      rw [show Θ ^ 5 = Θ * Θ ^ 4 by ring]
      exact mul_le_mul_of_nonneg_right hΘ (pow_nonneg w423507 4)
    linarith
  have w940100 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ w650868 (by norm_num)) w212805
  have hσ1 : (1 : ℝ) ≤ Θ ^ 2 := one_le_pow₀ w650868
  have w236722 : ∀ k : ℕ, k ≤ c → sc.T ^ k ≤ sc.T ^ c := fun k hk => pow_le_pow_right₀ w857782 hk
  have hh : sc.T ^ c ≤ h := hS.w370779.w712866
  have w420040 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ w857782) hh
  have w240912 : sc.T ^ 6 ≤ h := le_trans (w236722 6 (by omega)) hh
  have w700731 : Real.log (h * sc.T) ≤ Θ := hS.w198321
  have w958028 : (h * sc.T) ^ c ≤ sc.ω.Λ := hS.w370779.w659948
  set H := h * sc.T with w736681
  have w569163 : sc.T ≤ H := by rw [w736681]; exact le_mul_of_one_le_left w404670.le w420040
  have w119855 : (1 : ℝ) ≤ H := le_trans w857782 w569163
  have w152520 : 0 < H := by linarith
  have w908753 : (10 : ℝ) ^ 9 ≤ H := le_trans w102513 w569163
  have w269224 : (10 : ℝ) ≤ H := le_trans (by norm_num) w908753
  have hr : w142918 (H ^ 2) sc.T (1 / sc.T) :=
    { w414919 := le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_left₀ (by norm_num) w269224 2)
      w890057 := w102513
      w163366 := le_trans w569163 (le_self_pow₀ w119855 (by norm_num))
      w252365 := by
        calc sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
          _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_right w240912 (by positivity)
          _ ≤ h ^ 2 * sc.T ^ 2 := mul_le_mul_of_nonneg_right (le_self_pow₀ w420040 (by norm_num)) (by positivity)
          _ = H ^ 2 := by rw [w736681]; ring
      w458423 := le_rfl
      w922889 := by rw [div_le_one w404670]; exact w857782
      w644784 := ⟨sc.ω, by
        calc (H ^ 2) ^ 140 = H ^ 280 := by ring
          _ ≤ H ^ c := pow_le_pow_right₀ w119855 (by omega)
          _ ≤ sc.ω.Λ := w958028⟩ }
  have hcard : (Fintype.card (w536022 κ m) : ℝ) = κ * (m + 1) := by
    simp [w536022, Fintype.card_prod, Fintype.card_fin]
  have w587115 : 0 ≤ Real.log N :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have w728137 : Real.log (∏ _α : w536022 κ m, (N : ℝ)) ≤ (Θ ^ 2) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hcard]
    have w263410 : (κ : ℝ) ≤ Θ := hS.w592938
    have w394628 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith [hS.w937904]
    calc (κ : ℝ) * (m + 1) * Real.log N ≤ Θ * (2 * Θ) * Θ := by
          apply mul_le_mul _ hS.w880545 w587115 (mul_nonneg w423507 (by linarith))
          exact mul_le_mul w263410 w394628 (by positivity) w423507
      _ ≤ (Θ ^ 2) ^ 2 := by
          rw [show Θ * (2 * Θ) * Θ = 2 * Θ ^ 3 by ring, show (Θ ^ 2) ^ 2 = Θ * Θ ^ 3 by ring]
          exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg w423507 3)
  set s := sc.T ^ (1 / 2 : ℝ) with w039754
  have hs0 : 0 ≤ s := Real.rpow_nonneg w404670.le _
  have hss : s * s = sc.T := by rw [w039754, ← Real.rpow_add w404670]; norm_num
  have w344415 : 2 ≤ s := by
    by_contra hlt
    push_neg at hlt
    have : s * s < 2 * 2 := mul_self_lt_mul_self hs0 hlt
    linarith
  have w941848 : s ≤ sc.T / 2 := by
    have : 2 * s ≤ s * s := mul_le_mul_of_nonneg_right w344415 hs0
    linarith
  have w733219 : R' ≤ s := by linarith
  have w154330 : Real.log sc.T ≤ Θ := le_trans (Real.log_le_log w404670 w569163) w700731
  have w268732 : Real.log Θ ≤ Θ := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Θ)
    linarith
  have hK : 20 * ((1 : ℝ≥0) : ℝ) * Θ ^ 2 * (1 + Real.log (Θ ^ 2 / (1 / sc.T))) + 2 ≤ Θ ^ 4 := by
    rw [NNReal.coe_one, one_div, div_inv_eq_mul, Real.log_mul (pow_pos (by linarith) 2).ne' w404670.ne',
      Real.log_pow]
    have hA : 1 + (((2 : ℕ) : ℝ) * Real.log Θ + Real.log sc.T) ≤ 4 * Θ := by push_cast; linarith
    have hQ : 100 * Θ ^ 3 ≤ Θ ^ 4 := by
      calc 100 * Θ ^ 3 = Θ ^ 3 * 100 := by ring
        _ ≤ Θ ^ 3 * Θ := mul_le_mul_of_nonneg_left hΘ (pow_nonneg w423507 3)
        _ = Θ ^ 4 := by ring
    have w870891 : (1 : ℝ) ≤ Θ ^ 3 := one_le_pow₀ w650868
    calc 20 * 1 * Θ ^ 2 * (1 + (((2 : ℕ) : ℝ) * Real.log Θ + Real.log sc.T)) + 2
        ≤ 20 * 1 * Θ ^ 2 * (4 * Θ) + 2 := by gcongr
      _ = 80 * Θ ^ 3 + 2 := by ring
      _ ≤ Θ ^ 4 := by linarith
  have hρ : ((1 : ℝ≥0) : ℝ) ≤ sc.T := by rw [NNReal.coe_one]; exact w857782
  have hRT : R' ≤ sc.T := by linarith
  have hR'' : R' + 20 * ((1 : ℝ≥0) : ℝ) * Θ ^ 2 * (1 + Real.log (Θ ^ 2 / (1 / sc.T))) + 2 ≤ sc.T := by
    linarith
  have hD' : D ≤ H ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by positivity)]
    calc D * 10 ^ 9 ≤ D * H := mul_le_mul_of_nonneg_left w908753 hD0
      _ ≤ H * H := mul_le_mul_of_nonneg_right w706330 w152520.le
      _ = H ^ 2 := by ring
  have key := w662533 hr 1 hρ (fun _ : w536022 κ m => q) hσ1 w940100 w728137 hRT hR'' hD' w775088
  refine w975957 key ?_ ?_ ?_
  ·
    have : Θ ^ 4 ≤ Θ ^ C := pow_le_pow_right₀ w650868 (by omega)
    linarith
  ·
    rw [Real.log_pow]
    have w283242 : 4 * Θ ≤ sc.T := by
      calc 4 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) w423507
        _ = Θ ^ 2 := by ring
        _ ≤ sc.T := w940100
    have w122025 : sc.T ^ 7 ≤ sc.T ^ c := w236722 7 (by omega)
    have w911673 : 0 ≤ sc.T ^ 6 := by positivity
    have h' : 2 * sc.T ^ 6 * (((2 : ℕ) : ℝ) * Real.log H) ≤ sc.T ^ 7 := by
      push_cast
      calc 2 * sc.T ^ 6 * (2 * Real.log H) = sc.T ^ 6 * (4 * Real.log H) := by ring
        _ ≤ sc.T ^ 6 * sc.T := mul_le_mul_of_nonneg_left (by linarith) w911673
        _ = sc.T ^ 7 := by ring
    linarith
  ·
    have w754179 : (10 : ℝ) ≤ sc.T ^ (1 / 50 : ℝ) := by
      calc (10 : ℝ) = ((10 : ℝ) ^ (50 : ℕ)) ^ (1 / 50 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ sc.T ^ (1 / 50 : ℝ) := Real.rpow_le_rpow (by positivity) w502008 (by norm_num)
    have w337467 : (2 * ((1 : ℝ≥0) : ℝ) + 3) * (1 / sc.T) ≤ sc.T ^ (-(49 / 50 : ℝ)) := by
      calc (2 * ((1 : ℝ≥0) : ℝ) + 3) * (1 / sc.T) = 5 * sc.T ^ (-1 : ℝ) := by
            rw [NNReal.coe_one, Real.rpow_neg_one]
            ring
        _ ≤ sc.T ^ (1 / 50 : ℝ) * sc.T ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg w404670.le _)
        _ = sc.T ^ (-(49 / 50 : ℝ)) := by
            rw [← Real.rpow_add w404670]
            norm_num
    linarith

end w920300.Base.v476997
