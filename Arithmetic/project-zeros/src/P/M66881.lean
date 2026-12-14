module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M71756
public import P.M16091
public import P.M65007
public import P.M68962

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w594127

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

theorem w761210 (hH : w416668) : ∃ (w269188 : ℕ) (C : ℝ), ∀ ce : ℕ, w269188 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → w189047)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ w943200 w801927 em : ℝ),
    v724991 ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ w943200 w801927 em →
    ∀ Y : w682268 w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ w943200 w801927 em,
    w117493 (w648824.w581646 (1 / 2) (fun _ : σ => q₂) Y.y) ≤ C * Real.sqrt ((m + 1) * Fintype.card σ) := by
  refine ⟨0, 2, fun ce _ => ⟨0, fun c _ => ?_⟩⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ w943200 w801927 em H Y
  refine (w998294.w594035 (q' := fun _ : σ => q₂) Y.y).trans ?_
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.step.ge
  have hT : 1 ≤ sc.T := le_trans (one_le_pow₀ hΘ) H.step.pow_le
  have hh : 0 < h := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (one_le_pow₀ hT)) H.w370779.w712866
  have w387727 : η ≤ 1 / 50 := le_trans H.step.w536597 (by norm_num)
  have hmn : m ≤ sc.n := by exact_mod_cast H.w206267
  have hs0 : 0 ≤ Real.sqrt ((m + 1) * Fintype.card σ) := Real.sqrt_nonneg _
  by_cases hex : ∃ X : w131897 → Box fun _ : σ => q, w369767 X
  · obtain ⟨X, hX⟩ := hex
    obtain ⟨ζ, hζ, hN⟩ := Y.w305471
    rw [w865476 _ X hX]
    have h1 := w998294.w928424 (Y.y.Y X) ((w889322.v361912 fun α => (ζ α).tow889322).Y X)
    have h2 := hN X hX
    have h3 := w243482.w781025 hT hh H.step.w910063 w387727 hmn H.w191703 ζ hζ X hX
    have h4 := le_trans (le_abs_self _) (Real.abs_le_sqrt h3)
    have hc : (Fintype.card σ : ℝ) ≤ (m + 1) * Fintype.card σ := by
      have : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      nlinarith
    have h5 : e * Real.sqrt (Fintype.card σ) ≤ Real.sqrt ((m + 1) * Fintype.card σ) :=
      calc e * Real.sqrt (Fintype.card σ) ≤ 1 * Real.sqrt (Fintype.card σ) :=
            mul_le_mul_of_nonneg_right H.w174030 (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt ((m + 1) * Fintype.card σ) := by
            rw [one_mul]
            exact Real.sqrt_le_sqrt hc
    linarith
  · have h0 : w117493 Y.y = 0 := by
      unfold w117493
      rw [dif_neg hex]
    rw [h0]
    positivity

end w920300.v599355.w594127
