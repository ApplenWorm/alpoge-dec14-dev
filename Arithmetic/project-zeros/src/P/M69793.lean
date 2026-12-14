module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M83958
public import P.M00426
public import P.M33598

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w457763

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

theorem w806405 (hH : w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ w943200 w801927 em : ℝ),
    v724991 ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ w943200 w801927 em →
    ∀ Y : w682268 w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => w620148 (w476590 r (g α.1) α.2) (1 / 2))
      (fun α => w684653 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ w943200 w801927 em,
    v974137 (w308241 q₁ Y.y) w943200 (10 * w801927 + 300) (10 * em) := by
  refine ⟨0, fun ce _ => ⟨2000, fun c hc => ?_⟩⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ w943200 w801927 em H Y
  have w650868 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.step.ge
  have w462571 : Θ ^ 2000 ≤ sc.T := le_trans (pow_le_pow_right₀ w650868 hc) H.step.pow_le
  have w404670 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) w462571
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ w650868) w462571
  have key : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 w404670 (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact w462571
  have w190203 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have w775272 : (0 : ℝ) < q₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁))
  have w823810 : 0 ≤ Real.log q := Real.log_nonneg w190203
  have w181936 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right w775272.le (one_le_pow₀ w857782)) H.w639505
  have w868462 : Real.log q₁ ≤ Real.log q := Real.log_le_log w775272 w181936
  have hsum : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q ≤ w943200 := by
    rw [H.w127782]
    calc (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q ≤ Θ * Θ :=
          mul_le_mul H.step.names H.w221366 w823810 (by linarith)
      _ = Θ ^ 2 := by ring
      _ ≤ _ := key
  have w222481 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q₁ ≤ w943200 :=
    le_trans (mul_le_mul_of_nonneg_left w868462 (Nat.cast_nonneg _)) hsum
  have w562577 := w341571 (q' := fun _ : σ₀ × Fin (r + 1) => q₁) (θ := 1 / 10)
    (by rw [div_le_one (by norm_num)]; norm_num) Y.mod
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum)
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using w222481)
  have w387345 := w171939 10 w562577
  refine w132258 w387345 ?_ ?_
  · push_cast
    linarith
  · push_cast
    exact le_rfl

end w920300.v599355.w457763
