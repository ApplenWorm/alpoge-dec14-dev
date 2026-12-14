module

public import P.M91130
public import P.M72078
public import P.M09247
public import P.M23067
public import P.M00916
public import P.M33598
public import P.M37621
public import P.M19419
public import P.M05341
public import P.M27595

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.w919776

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w648824 w920300.v599355 w920300.Filter w920300.Base

theorem w240537 (hH : w883580.w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : w883580.w178017) (sc : w816080) (h η ε Θ : ℝ) (m κ kl w202795 N R : ℕ) [NeZero N],
    w437033 ce C c B x sc h η ε Θ m κ kl w202795 N R →
    ∀ (W : ℕ) [NeZero W], (W : ℝ) * sc.T ^ 10 ≤ N → (16 / ε) ^ m * sc.T ^ c ≤ W →
    ∀ (y : w889322 w (w502244.Box fun _ : w536022 κ m => N)) (R' D o U δ e₁ S Λ e : ℝ),
      1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → S ≤ sc.T ^ (1 / 1000 : ℝ) →
      sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      v542217 y R' D o → v974137 y S Λ e →
      w974681 sc (fun α : w536022 κ m => (w240087 η m α.2).w321324 h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : w536022 κ m, w551197 w sc W ((w144721 kl w202795 m α.2).w321324 h η), (∀ α, w464626 (ζ α)) →
        Le w961946 y (w889322.v361912 fun α => (ζ α).tow889322) e₁) →
      v542217 (w889322.smul 5 (w792382 (1 / 5) (fun _ : w536022 κ m => W) y)) (5 * R' + Θ ^ C) (5 * D + sc.T ^ c) (5 * o + sc.T ^ (-(49 / 50 : ℝ))) := by
  refine ⟨0, fun ce _ => ⟨5, 300, fun C c hC hc => ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl w202795 N R _ hSt W _ w556780 w292249 y R' D o U δ e₁ S Λ e w313588 w721891 hD0 w432260 w116903 w522544 he₁ he0
    w437587 w609081 hST w721042 w315701 hy hMod w831980 w649543
  have hs := hSt.w370779
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w735590 : 0 < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hSt.w076532
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w423507 : (0 : ℝ) ≤ Θ := by linarith
  have w264404 : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ w650868 hk).trans hSt.w817031
  have w337249 : ∀ k : ℕ, k ≤ c → sc.T ^ k ≤ h := fun k hk => (pow_le_pow_right₀ w857782 hk).trans hs.w712866
  have w210513 : Θ ^ 10 ≤ sc.T := w264404 10 (by omega)
  have w122025 : sc.T ^ 7 ≤ h := w337249 7 (by omega)
  have w420040 : 1 ≤ h := le_trans (one_le_pow₀ w857782) w122025
  have w133326 : 0 < h := by linarith
  have w155282 : (10000 : ℝ) ≤ Θ ^ 2 := by
    have := mul_le_mul hΘ hΘ (by norm_num) w423507; linarith
  have w963039 : 100 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hΘ w423507; linarith
  have w648977 : (10000000000 : ℝ) ≤ sc.T := by
    have a : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
    have b := w264404 5 (by omega)
    norm_num at a
    linarith
  have w154330 : Real.log sc.T ≤ Θ := by
    have : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log w735590 (le_mul_of_one_le_left w735590.le w420040)
    linarith [hSt.w198321]
  have w232724 : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    have : h * sc.T ^ 2 = (h * sc.T) * sc.T := by ring
    rw [this, Real.log_mul (by positivity) (by positivity)]
    linarith [hSt.w198321]
  have w245485 : 2 * Θ ≤ sc.T := by
    have := w264404 2 (by omega)
    linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have w537358 : (1 : ℝ) ≤ W := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne W)
  have w248166 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have w085399 : 0 ≤ Real.log W := Real.log_nonneg w537358
  have w419573 : (W : ℝ) ≤ N := by
    have a : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
    have b := mul_le_mul_of_nonneg_left a (by linarith : (0 : ℝ) ≤ W)
    linarith
  have w124252 : Real.log W ≤ Θ := (Real.log_le_log (by linarith) w419573).trans hSt.w880545
  have w602375 : sc.T ≤ W := by
    have w306891 : (1 : ℝ) ≤ (16 / ε) ^ m :=
      one_le_pow₀ (by rw [le_div_iff₀ hSt.ε_pos]; linarith [hSt.w421817])
    have a : sc.T ≤ sc.T ^ c := le_self_pow₀ w857782 (by omega)
    have b := mul_le_mul_of_nonneg_right w306891 (pow_nonneg w735590.le c)
    linarith
  have w637548 : 1 ≤ Real.log W := by
    have he : Real.exp 1 ≤ W := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hM : (Fintype.card (w536022 κ m) : ℝ) = κ * (m + 1) := by simp [w536022]
  have w169478 : (1 : ℝ) ≤ κ := by
    have : 0 < κ := by
      rw [hSt.w219194]
      exact Nat.ceil_pos.mpr (by have := hSt.ε_pos; positivity)
    exact_mod_cast this
  have hm0 : (0 : ℝ) ≤ m := by positivity
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = Real.sqrt ((Fintype.card (w536022 κ m) : ℝ) * (Real.log N + Real.log W)) :=
    ⟨_, rfl⟩
  have w042606 : σ ^ 2 = (Fintype.card (w536022 κ m) : ℝ) * (Real.log N + Real.log W) := by
    rw [hσ, Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))]
  have w732630 : 0 ≤ σ := by rw [hσ]; exact Real.sqrt_nonneg _
  have hσ1 : 1 ≤ σ := by
    have hk : (1 : ℝ) ≤ κ * (m + 1) := by
      have := mul_le_mul w169478 (by linarith : (1 : ℝ) ≤ m + 1) zero_le_one (by linarith); linarith
    have hsum : (1 : ℝ) ≤ Real.log N + Real.log W := by linarith
    have : 1 ≤ σ ^ 2 := by
      rw [w042606, hM]
      have := mul_le_mul hk hsum zero_le_one (by linarith)
      linarith
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self w732630 hlt
    linarith
  have w717674 : σ ≤ Θ ^ 2 := by
    have a1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hSt.w592938 (by linarith [hSt.w937904]) (by positivity) w423507
    have a2 : Real.log N + Real.log W ≤ 2 * Θ := by linarith [hSt.w880545]
    have a3 : (κ : ℝ) * (m + 1) * (Real.log N + Real.log W) ≤ Θ * (Θ + 1) * (2 * Θ) :=
      mul_le_mul a1 a2 (by linarith) (by positivity)
    have w560602 : 0 ≤ Θ ^ 2 * (Θ ^ 2 - 2 * Θ - 2) := mul_nonneg (by positivity) (by linarith)
    have : σ ^ 2 ≤ (Θ ^ 2) ^ 2 := by rw [w042606, hM]; linarith
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self (by positivity) hlt
    linarith
  have w940100 : σ ≤ sc.T := w717674.trans (w264404 2 (by omega))
  have w803135 : Real.log ((∏ _α : w536022 κ m, (N : ℝ)) * ∏ _α : w536022 κ m, (W : ℝ)) ≤ σ ^ 2 := by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ,
      Real.log_mul (pow_ne_zero _ (ne_of_gt (by linarith))) (pow_ne_zero _ (ne_of_gt (by linarith))),
      Real.log_pow, Real.log_pow, w042606]
    exact le_of_eq (by ring)
  have w262360 : 0 ≤ Real.log (σ / sc.T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hσ1 w857782)
  have hL : Real.log (σ / sc.T⁻¹) ≤ 2 * Θ := by
    rw [div_inv_eq_mul]
    have : Real.log (σ * sc.T) ≤ Real.log (sc.T ^ 2) :=
      Real.log_le_log (mul_pos (by linarith) w735590) (by rw [sq]; exact mul_le_mul_of_nonneg_right w940100 w735590.le)
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hA : 220 * σ * (1 + Real.log (σ / sc.T⁻¹)) + 10 ≤ 661 * Θ ^ 3 := by
    have h1 : σ * (1 + Real.log (σ / sc.T⁻¹)) ≤ Θ ^ 2 * (1 + 2 * Θ) :=
      mul_le_mul w717674 (by linarith) (by linarith) (by positivity)
    have t2 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
      have := mul_le_mul_of_nonneg_right hΘ (sq_nonneg Θ); linarith
    linarith
  have w874698 : 3306 * Θ ^ 3 ≤ Θ ^ 5 := by
    have := mul_le_mul_of_nonneg_right w155282 (pow_nonneg w423507 3)
    have := pow_nonneg w423507 3
    linarith
  have w134156 : 1 ≤ Θ ^ 3 := one_le_pow₀ w650868
  have hsq : sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) = sc.T := by
    rw [← Real.rpow_add w735590]; norm_num
  have hs0 : 0 ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_nonneg w735590.le _
  have w659897 : 10 ≤ sc.T ^ (1 / 2 : ℝ) := by
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self hs0 hlt
    linarith
  have hss : 10 * sc.T ^ (1 / 2 : ℝ) ≤ sc.T := by
    have := mul_le_mul_of_nonneg_right w659897 hs0; linarith
  have w212805 : Θ ^ 5 ≤ sc.T ^ (1 / 2 : ℝ) := by
    have : Θ ^ 5 * Θ ^ 5 ≤ sc.T := by linarith [w210513]
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self hs0 hlt
    linarith
  have w944431 : (100 : ℝ) ≤ sc.T ^ 2 := by
    have := mul_le_mul w857782 w879478 (by norm_num) w735590.le; linarith
  have w414016 : sc.T ≤ sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_right w857782 w735590.le; linarith
  have w358149 : sc.T ^ 2 ≤ h * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_right w420040 (sq_nonneg sc.T); linarith
  have hr : w142918 (h * sc.T ^ 2) sc.T sc.T⁻¹ := by
    refine ⟨?_, by linarith, ?_, ?_, le_of_eq (one_div _), inv_le_one_of_one_le₀ w857782, ⟨sc.ω, ?_⟩⟩
    · linarith
    · linarith
    · have w911673 : sc.T ^ 6 ≤ h := w337249 6 (by omega)
      have : sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right w911673 (by positivity)
    · have w646872 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w420040 w857782
      have w502788 : h * sc.T ^ 2 ≤ (h * sc.T) ^ 2 := by
        have := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left w133326.le w420040) (sq_nonneg sc.T); linarith
      calc (h * sc.T ^ 2) ^ 140 ≤ ((h * sc.T) ^ 2) ^ 140 :=
            pow_le_pow_left₀ (by positivity) w502788 140
        _ = (h * sc.T) ^ 280 := by ring
        _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ w646872 (by omega)
        _ ≤ sc.ω.Λ := hs.w659948
  have w633068 : 0 ≤ h * sc.T := by positivity
  have a1 : h * sc.T * 10000000000 ≤ h * sc.T * sc.T := mul_le_mul_of_nonneg_left w648977 w633068
  have a2 : sc.T ^ 8 ≤ h * sc.T := by
    have := mul_le_mul_of_nonneg_right w122025 w735590.le; linarith
  have a3 : 100 * sc.T ^ 7 ≤ sc.T ^ 8 := by
    have := mul_le_mul_of_nonneg_right w879478 (pow_nonneg w735590.le 7); linarith
  have hP : sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 7 := by
    have := mul_le_mul_of_nonneg_left (w232724.trans w245485) (pow_nonneg w735590.le 6); linarith
  have w605641 : sc.T ^ 8 ≤ sc.T ^ c := pow_le_pow_right₀ w857782 (by omega)
  have w348618 : D ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hD1 : D + 10 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have w393594 : 0 ≤ sc.T ^ 7 := pow_nonneg w735590.le 7
  have w414111 : (53 : ℝ) ≤ sc.T ^ (1 / 50 : ℝ) := by
    have b : (53 : ℝ) ^ 50 ≤ sc.T := by
      have a : (53 : ℝ) ^ 50 ≤ Θ ^ 50 := pow_le_pow_left₀ (by norm_num) (by linarith) 50
      linarith [w264404 50 (by omega)]
    calc (53 : ℝ) = ((53 : ℝ) ^ (50 : ℕ)) ^ (1 / 50 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ sc.T ^ (1 / 50 : ℝ) := Real.rpow_le_rpow (by positivity) b (by norm_num)
  have w317615 : 53 * sc.T⁻¹ ≤ sc.T ^ (-(49 / 50 : ℝ)) := by
    have hsplit : sc.T ^ (-(49 / 50 : ℝ)) = sc.T⁻¹ * sc.T ^ (1 / 50 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add w735590]; norm_num
    rw [hsplit]
    have : 0 < sc.T⁻¹ := inv_pos.mpr w735590
    have := mul_le_mul_of_nonneg_left w414111 this.le
    linarith
  have w836543 : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w857782
  have w584268 : Θ ^ 5 ≤ Θ ^ C := pow_le_pow_right₀ w650868 hC
  have w551013 : R' ≤ sc.T := by linarith
  have hR1 : R' + 100 * (((1 / 5 : ℝ≥0) : ℝ) + 2) * σ * (1 + Real.log (σ / sc.T⁻¹)) + 10 ≤ sc.T := by
    push_cast; linarith
  have w562577 := w888137 (q := fun _ : w536022 κ m => N) (y := y) hr (1 / 5)
    (by exact_mod_cast (by linarith : (1 / 5 : ℝ) ≤ sc.T)) (fun _ : w536022 κ m => W) hσ1 w940100 w803135 w551013 hR1 w348618 hy
  have w387345 := w949402 hr 5 (by exact_mod_cast (by linarith : (5 : ℝ) ≤ sc.T)) hR1 hD1 w562577
  refine w975957 w387345 ?_ ?_ ?_
  · push_cast; linarith
  · push_cast; linarith
  · push_cast; linarith

end w920300.Base.w919776
