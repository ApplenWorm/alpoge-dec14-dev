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

set_option maxHeartbeats 800000 in
theorem w425817 (hH : w416668) : ∃ (w269188 : ℕ) (C : ℝ), ∀ ce : ℕ, w269188 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → w189047)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ w943200 w801927 em : ℝ),
    v724991 ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ w943200 w801927 em →
    ∀ Y : w682268 w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ w943200 w801927 em,
    v542217 (w648824.w581646 (1 / 2) (fun _ : σ => q₂) Y.y) (R + Θ ^ C) (D + sc.T ^ c) (o + sc.T ^ (-(9 / 10 : ℝ))) := by
  refine ⟨0, 4, fun ce _ => ⟨1260, fun c hc => ?_⟩⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ w943200 w801927 em hy Y
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hy.step.ge
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have hc1 : 1 ≤ c := by omega
  have w731313 : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk =>
    (pow_le_pow_right₀ w650868 hk).trans hy.step.pow_le
  have w671688 : Θ ≤ sc.T := by simpa using w731313 1 hc1
  have w472762 : Θ ^ 4 ≤ sc.T := w731313 4 (by omega)
  have w236722 : ∀ k : ℕ, k ≤ c → sc.T ^ k ≤ sc.T ^ c := fun k hk => pow_le_pow_right₀ w857782 hk
  have hh : sc.T ≤ h := by
    have := hy.w370779.w712866
    exact (by simpa using w236722 1 hc1 : sc.T ≤ sc.T ^ c).trans this
  have w420040 : (1 : ℝ) ≤ h := by linarith
  have w646872 : (100 : ℝ) ≤ h * sc.T := by nlinarith
  have w306346 : (1 : ℝ) ≤ h * sc.T := by linarith
  have w154330 : Real.log sc.T ≤ Θ := by
    refine le_trans ?_ hy.step.hT
    exact Real.log_le_log (by linarith) (by nlinarith)
  set S : ℝ := (h * sc.T) ^ 9 with hS
  set S₁ : ℝ := 30 * sc.T with hS₁
  set δ' : ℝ := sc.T ^ (-(9 / 10 : ℝ)) / 30 with w472162
  have w536135 : 0 < sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have w836543 : sc.T⁻¹ ≤ sc.T ^ (-(9 / 10 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w088852 : (100 : ℝ) ^ 8 ≤ (h * sc.T) ^ 8 := pow_le_pow_left₀ (by norm_num) w646872 8
  have w228254 : 10 ^ 9 * (h * sc.T) ≤ S := by
    rw [hS, pow_succ]; nlinarith
  have w687945 : (30 * sc.T) ^ 8 ≤ S := by
    have h1 : (30 * sc.T) ^ 8 ≤ (h * sc.T) ^ 8 :=
      pow_le_pow_left₀ (by linarith) (by nlinarith) 8
    have h2 : (h * sc.T) ^ 8 ≤ (h * sc.T) ^ 9 := pow_le_pow_right₀ w306346 (by norm_num)
    linarith
  have w798747 : (100 : ℝ) ^ 5 ≤ sc.T := by
    refine le_trans ?_ (w731313 5 (by omega))
    exact pow_le_pow_left₀ (by norm_num) hΘ 5
  have w080981 : w142918 S S₁ δ' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : (1 : ℝ) ≤ (h * sc.T) ^ 8 := one_le_pow₀ w306346
      nlinarith
    · rw [hS₁]; nlinarith
    · have h1 : (1 : ℝ) ≤ S₁ := by rw [hS₁]; linarith
      have h2 : S₁ ≤ S₁ ^ 8 := le_self_pow₀ h1 (by norm_num)
      exact h2.trans w687945
    · exact w687945
    · rw [hS₁, w472162, one_div, mul_inv]
      have : (30 : ℝ)⁻¹ * sc.T⁻¹ ≤ (30 : ℝ)⁻¹ * sc.T ^ (-(9 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left w836543 (by norm_num)
      linarith
    · rw [w472162]
      have : sc.T ^ (-(9 / 10 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num)
      linarith
    · refine ⟨sc.ω, ?_⟩
      rw [hS, ← pow_mul]
      exact (pow_le_pow_right₀ w306346 (by omega)).trans hy.w370779.w659948
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have w992766 : (1 : ℝ) ≤ q₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₂)
  have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
  have w779590 : (q₂ : ℝ) ≤ q := by nlinarith [hy.w016430]
  have hlq : Real.log q ≤ Θ := hy.w221366
  have w881253 : 0 ≤ Real.log q := Real.log_nonneg w094685
  have w269661 : Real.log q₂ ≤ Real.log q := Real.log_le_log (by linarith) w779590
  have w763537 : 0 ≤ Real.log q₂ := Real.log_nonneg w992766
  have hM : (Fintype.card σ : ℝ) ≤ Θ := hy.step.names
  have w646646 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have w046396 : Real.log ((∏ _α : σ, (q : ℝ)) * ∏ _α : σ, (q₂ : ℝ)) ≤ (2 * Θ) ^ 2 := by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (Fintype.card σ : ℝ) * Real.log q ≤ Θ * Θ := mul_le_mul hM hlq w881253 (by linarith)
    have h2 : (Fintype.card σ : ℝ) * Real.log q₂ ≤ Θ * Θ :=
      mul_le_mul hM (w269661.trans hlq) w763537 (by linarith)
    nlinarith
  have hθ : (((1 / 2 : ℝ≥0)) : ℝ) = 1 / 2 := by norm_num
  have w463900 : Real.log (2 * Θ / δ') ≤ 3 * Θ := by
    have hpos : 0 < 2 * Θ / δ' := by rw [w472162]; positivity
    have hle : 2 * Θ / δ' ≤ sc.T ^ 3 := by
      rw [w472162, div_le_iff₀ (by positivity)]
      have h1 : sc.T ^ 3 * (sc.T ^ (-(9 / 10 : ℝ)) / 30) ≥ sc.T ^ 3 * (sc.T⁻¹ / 30) := by
        have : sc.T⁻¹ / 30 ≤ sc.T ^ (-(9 / 10 : ℝ)) / 30 := by linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have h2 : sc.T ^ 3 * (sc.T⁻¹ / 30) = sc.T * sc.T / 30 := by
        field_simp
      nlinarith
    calc Real.log (2 * Θ / δ') ≤ Real.log (sc.T ^ 3) := Real.log_le_log hpos hle
      _ = 3 * Real.log sc.T := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * Θ := by linarith
  have hK : 200 * (((1 / 2 : ℝ≥0) : ℝ) + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) + 20 ≤ Θ ^ 4 := by
    rw [hθ]
    have h1 : 0 ≤ 1000 * Θ := by linarith
    have h2 : 1000 * Θ * (1 + Real.log (2 * Θ / δ')) ≤ 1000 * Θ * (1 + 3 * Θ) :=
      mul_le_mul_of_nonneg_left (by linarith) h1
    have h3 : 200 * ((1 : ℝ) / 2 + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) =
        1000 * Θ * (1 + Real.log (2 * Θ / δ')) := by ring
    have h4 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
    nlinarith
  have hR : R ≤ Θ := hy.w998467
  have hsplit := w648824.w966452 (q := fun _ : σ => q) (q' := fun _ : σ => q₂) w080981 (1 / 2)
    (by rw [hθ, hS₁]; linarith) (s := 2 * Θ) (by linarith) (by rw [hS₁]; linarith) w046396
    (by rw [hS₁]; linarith)
    (by rw [hS₁]; linarith)
    (by
      have : D ≤ h * sc.T := hy.w855316
      rw [le_div_iff₀ (by norm_num)]; nlinarith)
    Y.rat
  refine w975957 hsplit ?_ ?_ ?_
  · have : Θ ^ (4 : ℝ) = Θ ^ 4 := by exact_mod_cast Real.rpow_natCast Θ 4
    rw [this]; linarith
  · have w604852 : Real.log S ≤ 9 * Θ := by
      rw [hS, Real.log_pow]; push_cast; linarith [hy.step.hT]
    have w911673 : 0 ≤ 20 * S₁ ^ 6 := by positivity
    have h1 : 20 * S₁ ^ 6 * Real.log S ≤ 20 * S₁ ^ 6 * (9 * sc.T) :=
      mul_le_mul_of_nonneg_left (by linarith) w911673
    have h2 : 20 * S₁ ^ 6 * (9 * sc.T) = 131220000000 * sc.T ^ 7 := by rw [hS₁]; ring
    have h3 : (10 : ℝ) ^ 12 ≤ sc.T ^ 6 := by
      calc (10 : ℝ) ^ 12 = 100 ^ 6 := by norm_num
        _ ≤ sc.T ^ 6 := pow_le_pow_left₀ (by norm_num) hT 6
    have h4 : sc.T ^ 13 ≤ sc.T ^ c := w236722 13 (by omega)
    have h5 : sc.T ^ 13 = sc.T ^ 7 * sc.T ^ 6 := by ring
    have h7 : 0 ≤ sc.T ^ 7 := by positivity
    nlinarith
  · rw [hθ, w472162]
    nlinarith

end w920300.v599355.w594127
