module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M83958
public import P.M00426
public import P.M18587
public import P.M65007
public import P.M68962

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w457763

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

theorem w247283 {r : ℕ} {η : ℝ} (hη : 0 < η) (g : ℤ → ℕ)
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) (l : ℕ) :
    (w515581 r g l).v364617 r 0 (w771498.w355499 η) := by
  refine ⟨fun k i j hij => ?_, fun j k => w128569 r g l j k, fun j k hj => ?_, fun j k w713276 => ?_⟩
  · show w515581 r g l j k ≤ w515581 r g l i k
    unfold w515581
    by_cases h1 : j < g k
    · have h2 : i < g k := lt_of_le_of_lt hij h1
      rw [if_pos h1, if_pos h2]
      apply Real.toNNReal_le_toNNReal
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r)
      have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
      have w978027 : max 0 ((l : ℝ) + i + 1 - g k) ≤ max 0 ((l : ℝ) + j + 1 - g k) :=
        max_le_max le_rfl (by linarith)
      linarith
    · rw [if_neg h1]
      exact zero_le
  · show w515581 r g l j k = 0
    unfold w515581
    split_ifs
    · rw [Real.toNNReal_eq_zero]
      have hj' : (r : ℝ) ≤ j := by exact_mod_cast hj
      have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      have w978027 := le_max_left 0 ((l : ℝ) + j + 1 - g k)
      exact div_nonpos_iff.2 (Or.inr ⟨by linarith, Nat.cast_nonneg r⟩)
    · rfl
  · have w940972 : j < g k := by
      by_contra w940972
      apply w713276
      unfold w515581
      rw [if_neg w940972]
    have hgk : g k ≠ 0 := by omega
    obtain ⟨hlo, hhi⟩ := hg k hgk
    have w532320 : 0 ≤ k := by
      by_contra hk
      push_neg at hk
      have w371724 : (k : ℝ) * η < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hk) hη
      have := Real.exp_lt_exp.2 w371724
      rw [Real.exp_zero] at this
      linarith
    refine ⟨w532320, ?_⟩
    have w463900 : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
      have := Real.log_le_log (Real.exp_pos _) hhi
      rwa [Real.log_exp] at this
    have w445158 : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
    have w794563 : (k : ℝ) < Real.log 1.8 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    unfold w771498.w355499
    exact Int.cast_lt.mp (lt_of_lt_of_le w794563 (Int.le_ceil _))

theorem w761210 (hH : w416668) : ∃ (w269188 : ℕ) (C : ℝ), ∀ ce : ℕ, w269188 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ w943200 w801927 em : ℝ),
    v724991 ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ w943200 w801927 em →
    ∀ Y : w682268 w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => w620148 (w476590 r (g α.1) α.2) (1 / 2))
      (fun α => w684653 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ w943200 w801927 em,
    w117493 (w308241 q₁ Y.y) ≤ C * Real.sqrt ((r + 1) * Fintype.card (σ₀ × Fin (r + 1))) := by
  obtain ⟨w269188, hce⟩ := w123772 hH
  refine ⟨w269188, 12, fun ce w172688 => ?_⟩
  obtain ⟨c₀, hc⟩ := hce ce w172688
  refine ⟨c₀, fun c hc₀ => ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ w943200 w801927 em H Y
  obtain ⟨ζ, hζ, hN⟩ := hc c hc₀ Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ w943200 w801927 em H Y
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.step.ge
  have hT : 1 ≤ sc.T := le_trans (one_le_pow₀ hΘ) H.step.pow_le
  have hh : 0 < h := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (one_le_pow₀ hT)) H.w370779.w712866
  have w387727 : η ≤ 1 / 50 := le_trans H.w551512 (by norm_num)
  have hrn : r ≤ sc.n := by exact_mod_cast H.r_le
  have hs0 : 0 ≤ Real.sqrt (((r : ℝ) + 1) * Fintype.card (σ₀ × Fin (r + 1))) := Real.sqrt_nonneg _
  by_cases hex : ∃ X : w131897 → Box fun _ : σ₀ × Fin (r + 1) => q, w369767 X
  · obtain ⟨X, hX⟩ := hex
    rw [w865476 _ X hX]
    have h1 := w998294.w928424 ((w308241 q₁ Y.y).Y X) ((w889322.v361912 fun α => (ζ α).tow889322).Y X)
    have h2 := hN X hX
    have h3 := w243482.w781025 hT hh H.w890138 w387727 hrn
      (fun α => w247283 H.w890138 (g α.1) (H.depth.2 α.1) α.2) ζ hζ X hX
    have h4 := le_trans (le_abs_self _) (Real.abs_le_sqrt h3)
    have w032394 : w648824.v670591 sc 9 ≤ 1 := by
      unfold w648824.v670591
      exact Real.rpow_le_one_of_one_le_of_nonpos hT (by rw [neg_nonpos]; positivity)
    have hcM : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ ((r : ℝ) + 1) * Fintype.card (σ₀ × Fin (r + 1)) := by
      have : (0 : ℝ) ≤ Fintype.card (σ₀ × Fin (r + 1)) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      nlinarith
    have w630804 := Real.sqrt_le_sqrt hcM
    have w631381 : 0 ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := Real.sqrt_nonneg _
    have h5 : (10 * e + w648824.v670591 sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) ≤
        11 * Real.sqrt (((r : ℝ) + 1) * Fintype.card (σ₀ × Fin (r + 1))) := by
      have w911673 : 10 * e + w648824.v670591 sc 9 ≤ 11 := by linarith [H.w174030]
      calc (10 * e + w648824.v670591 sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))
          ≤ 11 * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := mul_le_mul_of_nonneg_right w911673 w631381
        _ ≤ 11 * Real.sqrt (((r : ℝ) + 1) * Fintype.card (σ₀ × Fin (r + 1))) := by linarith
    linarith
  · have h0 : w117493 (w308241 q₁ Y.y) = 0 := by
      unfold w117493
      rw [dif_neg hex]
    rw [h0]
    positivity

end w920300.v599355.w457763
