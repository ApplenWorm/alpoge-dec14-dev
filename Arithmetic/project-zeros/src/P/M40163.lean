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

theorem w752860 (hH : w883580.w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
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
      v974137 (w889322.smul 5 (w792382 (1 / 5) (fun _ : w536022 κ m => W) y)) (sc.T ^ (1 / 1000 : ℝ)) (5 * Λ + 100) (5 * e) := by
  refine ⟨0, fun ce _ => ⟨0, 4000, fun C c _ hc => ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl w202795 N R _ H W _ w556780 _ y R' D o U δ e₁ S Λ e _ _ _ _ _ _ _ _ w437587 _ hS _ _ _
    hMod _ _
  have w650868 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.w076532
  have w285456 : (100 : ℝ) ≤ Θ := H.w076532
  have w462571 : Θ ^ 4000 ≤ sc.T := le_trans (pow_le_pow_right₀ w650868 hc) H.w817031
  have w404670 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) w462571
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ w650868) w462571
  have key : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 4 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 w404670 (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact w462571
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have w547309 : (0 : ℝ) < W := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne W))
  have w248166 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have w419573 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right w547309.le (one_le_pow₀ w857782)) w556780
  have w124252 : Real.log W ≤ Real.log N := Real.log_le_log w547309 w419573
  have hcard : (Fintype.card (w536022 κ m) : ℝ) ≤ Θ * (2 * Θ) := by
    simp only [w536022, Fintype.card_prod, Fintype.card_fin]
    push_cast
    have hm : (m : ℝ) ≤ Θ := H.w937904
    have hκ : (κ : ℝ) ≤ Θ := H.w592938
    exact mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have w401818 : (Fintype.card (w536022 κ m) : ℝ) * Real.log N ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have w587115 : Real.log N ≤ Θ := H.w880545
    calc (Fintype.card (w536022 κ m) : ℝ) * Real.log N ≤ (Θ * (2 * Θ)) * Θ :=
          mul_le_mul hcard w587115 w248166 (by positivity)
      _ = Θ ^ 3 * 2 := by ring
      _ ≤ Θ ^ 3 * Θ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = Θ ^ 4 := by ring
      _ ≤ _ := key
  have w310528 : (Fintype.card (w536022 κ m) : ℝ) * Real.log W ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left w124252 (Nat.cast_nonneg _)) w401818
  have w768060 := w315015 hMod w437587 hS
  have w562577 := w341571 (q' := fun _ : w536022 κ m => W) (θ := 1 / 5)
    (by rw [div_le_one (by norm_num)]; norm_num) w768060
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using w401818)
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using w310528)
  have w387345 := w171939 5 w562577
  refine w132258 w387345 ?_ ?_
  · push_cast
    linarith
  · push_cast
    exact le_rfl

end w920300.Base.w919776
