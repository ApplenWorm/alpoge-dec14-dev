module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M71756
public import P.M16091

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w594127

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

theorem w806405 (hH : w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → w189047)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ w943200 w801927 em : ℝ),
    v724991 ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ w943200 w801927 em →
    ∀ Y : w682268 w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ w943200 w801927 em,
    v974137 (w648824.w581646 (1 / 2) (fun _ : σ => q₂) Y.y) w943200 (w801927 + 20) em := by
  refine ⟨0, fun ce _ => ⟨2000, fun c hc => ?_⟩⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ w943200 w801927 em H Y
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
  have w373966 : (0 : ℝ) < q₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₂))
  have w823810 : 0 ≤ Real.log q := Real.log_nonneg w190203
  have w779590 : (q₂ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right w373966.le (one_le_pow₀ w857782)) H.w016430
  have w617001 : Real.log q₂ ≤ Real.log q := Real.log_le_log w373966 w779590
  have hsum : (Fintype.card σ : ℝ) * Real.log q ≤ w943200 := by
    rw [H.w127782]
    calc (Fintype.card σ : ℝ) * Real.log q ≤ Θ * Θ :=
          mul_le_mul H.step.names H.w221366 w823810 (by linarith)
      _ = Θ ^ 2 := by ring
      _ ≤ _ := key
  have w211822 : (Fintype.card σ : ℝ) * Real.log q₂ ≤ w943200 :=
    le_trans (mul_le_mul_of_nonneg_left w617001 (Nat.cast_nonneg _)) hsum
  refine w648824.w471327 (q' := fun _ : σ => q₂) (by norm_num) Y.mod ?_ ?_
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using w211822

end w920300.v599355.w594127
