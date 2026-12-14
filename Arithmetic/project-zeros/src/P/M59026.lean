module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M83958
public import P.M00426

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w457763

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

set_option maxHeartbeats 800000 in
theorem w425817 (hH : w416668) : ∃ (w269188 : ℕ) (C : ℝ), ∀ ce : ℕ, w269188 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ w943200 w801927 em : ℝ),
    v724991 ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ w943200 w801927 em →
    ∀ Y : w682268 w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => w620148 (w476590 r (g α.1) α.2) (1 / 2))
      (fun α => w684653 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ w943200 w801927 em,
    v542217 (w308241 q₁ Y.y) (10 * R + Θ ^ C) (10 * (D + sc.T ^ c)) (10 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
  refine ⟨0, 5, fun ce _ => ⟨1260, fun c hc => ?_⟩⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ w943200 w801927 em hy Y
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : sc.T ≠ 0 := ne_of_gt (by linarith)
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
  have w798747 : (100 : ℝ) ^ 5 ≤ sc.T := by
    refine le_trans ?_ (w731313 5 (by omega))
    exact pow_le_pow_left₀ (by norm_num) hΘ 5
  have w957931 : (10 : ℝ) ^ 10 ≤ sc.T := by norm_num at w798747 ⊢; linarith
  have w414016 : sc.T * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right hh (by linarith)
  set S : ℝ := (h * sc.T) ^ 9 with hS
  set S₁ : ℝ := 300 * sc.T with hS₁
  set δ' : ℝ := sc.T ^ (-(9 / 10 : ℝ)) / 300 with w472162
  have w536135 : 0 < sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have w836543 : sc.T⁻¹ ≤ sc.T ^ (-(9 / 10 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w735322 : sc.T ^ (-(9 / 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num)
  have w649866 : δ' ≤ 1 := by rw [w472162]; linarith
  have w522544 : 0 ≤ δ' := by rw [w472162]; positivity
  have w392084 : 300 * sc.T ≤ h * sc.T := by nlinarith
  have w120189 : (300 * sc.T) ^ 8 ≤ (h * sc.T) ^ 8 := pow_le_pow_left₀ (by linarith) w392084 8
  have w526351 : (h * sc.T) ^ 8 ≤ (h * sc.T) ^ 9 := pow_le_pow_right₀ w306346 (by norm_num)
  have w018363 : (300 * sc.T) ^ 8 ≤ S := w120189.trans w526351
  have w080981 : w142918 S S₁ δ' := by
    refine ⟨?_, ?_, ?_, w018363, ?_, w649866, ?_⟩
    · have : h * sc.T ≤ (h * sc.T) ^ 9 := le_self_pow₀ w306346 (by norm_num)
      linarith
    · rw [hS₁]; norm_num at w957931 ⊢; linarith
    · have h1 : (1 : ℝ) ≤ S₁ := by rw [hS₁]; linarith
      exact (le_self_pow₀ h1 (by norm_num)).trans w018363
    · rw [hS₁, w472162, one_div, mul_inv]
      have : (300 : ℝ)⁻¹ * sc.T⁻¹ ≤ (300 : ℝ)⁻¹ * sc.T ^ (-(9 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left w836543 (by norm_num)
      linarith
    · refine ⟨sc.ω, ?_⟩
      rw [hS, ← pow_mul]
      exact (pow_le_pow_right₀ w306346 (by omega)).trans hy.w370779.w659948
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have w266877 : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₁)
  have w472658 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
  have w181936 : (q₁ : ℝ) ≤ q := by nlinarith [hy.w639505]
  have hlq : Real.log q ≤ Θ := hy.w221366
  have w881253 : 0 ≤ Real.log q := Real.log_nonneg w094685
  have w676072 : Real.log q₁ ≤ Real.log q := Real.log_le_log (by linarith) w181936
  have w726958 : 0 ≤ Real.log q₁ := Real.log_nonneg w266877
  have hM : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ Θ := hy.step.names
  have w046396 : Real.log ((∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) * ∏ _α : σ₀ × Fin (r + 1), (q₁ : ℝ)) ≤
      (2 * Θ) ^ 2 := by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q ≤ Θ * Θ :=
      mul_le_mul hM hlq w881253 (by linarith)
    have h2 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q₁ ≤ Θ * Θ :=
      mul_le_mul hM (w676072.trans hlq) w726958 (by linarith)
    nlinarith
  have hθ : (((1 / 10 : ℝ≥0)) : ℝ) = 1 / 10 := by norm_num
  have w754179 : (((10 : ℝ≥0)) : ℝ) = 10 := by norm_num
  have w463900 : Real.log (2 * Θ / δ') ≤ 3 * Θ := by
    have hpos : 0 < 2 * Θ / δ' := by rw [w472162]; positivity
    have hle : 2 * Θ / δ' ≤ sc.T ^ 3 := by
      rw [w472162, div_le_iff₀ (by positivity)]
      have h1 : sc.T ^ 3 * (sc.T ^ (-(9 / 10 : ℝ)) / 300) ≥ sc.T ^ 3 * (sc.T⁻¹ / 300) := by
        have : sc.T⁻¹ / 300 ≤ sc.T ^ (-(9 / 10 : ℝ)) / 300 := by linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have h2 : sc.T ^ 3 * (sc.T⁻¹ / 300) = sc.T * sc.T / 300 := by
        field_simp
      nlinarith
    calc Real.log (2 * Θ / δ') ≤ Real.log (sc.T ^ 3) := Real.log_le_log hpos hle
      _ = 3 * Real.log sc.T := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * Θ := by
        have w154330 : Real.log sc.T ≤ Θ := by
          refine le_trans ?_ hy.step.hT
          exact Real.log_le_log (by linarith) (by nlinarith)
        linarith
  have hK : 100 * (((1 / 10 : ℝ≥0) : ℝ) + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) + 10 ≤
      1300 * Θ ^ 2 := by
    rw [hθ]
    have h1 : 0 ≤ 420 * Θ := by linarith
    have h2 : 420 * Θ * (1 + Real.log (2 * Θ / δ')) ≤ 420 * Θ * (1 + 3 * Θ) :=
      mul_le_mul_of_nonneg_left (by linarith) h1
    have h3 : 100 * ((1 : ℝ) / 10 + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) =
        420 * Θ * (1 + Real.log (2 * Θ / δ')) := by ring
    nlinarith
  have w155282 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have w327485 : Θ ≤ Θ ^ 2 := by nlinarith
  have w500862 : 10000 * Θ ^ 2 ≤ Θ ^ 4 := by
    have : Θ ^ 4 = Θ ^ 2 * Θ ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right w155282 (by positivity)
  have w134156 : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hΘ 3
  have w212805 : 10 ^ 6 * Θ ^ 2 ≤ Θ ^ 5 := by
    have : Θ ^ 5 = Θ ^ 2 * Θ ^ 3 := by ring
    rw [this, mul_comm]; exact mul_le_mul_of_nonneg_left w134156 (by positivity)
  have hR : R ≤ Θ := hy.w998467
  have hRS : R ≤ S₁ := by rw [hS₁]; linarith
  have hRK : R + 100 * (((1 / 10 : ℝ≥0) : ℝ) + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) + 10 ≤ S₁ := by
    rw [hS₁]; linarith
  have hD0 : D ≤ h * sc.T := hy.w855316
  have w944431 : (10 : ℝ) ^ 20 ≤ sc.T ^ 2 := by
    calc (10 : ℝ) ^ 20 = ((10 : ℝ) ^ 10) ^ 2 := by norm_num
      _ ≤ sc.T ^ 2 := pow_le_pow_left₀ (by norm_num) w957931 2
  have hX : (10 : ℝ) ^ 20 ≤ h * sc.T := by nlinarith
  have w604852 : Real.log S ≤ 9 * sc.T := by
    have : Real.log S ≤ 9 * Θ := by
      rw [hS, Real.log_pow]; push_cast; linarith [hy.step.hT]
    linarith
  have hS1 : (1 : ℝ) ≤ S := by rw [hS]; exact one_le_pow₀ w306346
  have w671926 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) (Real.log_nonneg hS1)
  have hA : S₁ ^ 6 * Real.log S ≤ 9 * 300 ^ 6 * sc.T ^ 7 := by
    have w911673 : 0 ≤ S₁ ^ 6 := by positivity
    calc S₁ ^ 6 * Real.log S ≤ S₁ ^ 6 * (9 * sc.T) := mul_le_mul_of_nonneg_left w604852 w911673
      _ = 9 * 300 ^ 6 * sc.T ^ 7 := by rw [hS₁]; ring
  have w122025 : sc.T ^ 7 ≤ (h * sc.T) ^ 4 := by
    have e1 : sc.T ^ 7 ≤ sc.T ^ 8 := pow_le_pow_right₀ w857782 (by norm_num)
    have e2 : sc.T ^ 8 = (sc.T * sc.T) ^ 4 := by ring
    have w694113 : (sc.T * sc.T) ^ 4 ≤ (h * sc.T) ^ 4 := pow_le_pow_left₀ (by positivity) w414016 4
    linarith
  have hX1 : h * sc.T ≤ (h * sc.T) ^ 4 := le_self_pow₀ w306346 (by norm_num)
  have w888333 : (10 : ℝ) ^ 100 ≤ (h * sc.T) ^ 5 := by
    calc (10 : ℝ) ^ 100 = ((10 : ℝ) ^ 20) ^ 5 := by norm_num
      _ ≤ (h * sc.T) ^ 5 := pow_le_pow_left₀ (by norm_num) hX 5
  have w284504 : 0 ≤ (h * sc.T) ^ 4 := by positivity
  have w681511 : S = (h * sc.T) ^ 4 * (h * sc.T) ^ 5 := by rw [hS]; ring
  have w619423 : (10 : ℝ) ^ 100 * (h * sc.T) ^ 4 ≤ (h * sc.T) ^ 4 * (h * sc.T) ^ 5 := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left w888333 w284504
  have w731726 : D + 10 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have w868476 : D ≤ S / 10 ^ 9 := by linarith
  have w562577 := v477383.w888137 (q := fun _ : σ₀ × Fin (r + 1) => q) w080981 (1 / 10)
    (by rw [hθ, hS₁]; linarith) (fun _ => q₁) (σ := 2 * Θ) (by linarith) (by rw [hS₁]; linarith) w046396 hRS
    hRK w868476 Y.rat
  have w387345 := v477383.w949402 w080981 10 (by rw [w754179, hS₁]; linarith) hRK w731726 w562577
  unfold w308241
  refine w975957 w387345 ?_ ?_ ?_
  · have w574061 : Θ ^ (5 : ℝ) = Θ ^ 5 := by exact_mod_cast Real.rpow_natCast Θ 5
    rw [w754179, w574061]; linarith
  · have w629847 : sc.T ^ 9 ≤ sc.T ^ c := w236722 9 (by omega)
    have w037889 : 0 ≤ sc.T ^ 7 := by positivity
    have w089285 : sc.T ^ 9 = sc.T ^ 7 * sc.T ^ 2 := by ring
    have w960341 : (10 : ℝ) ^ 20 * sc.T ^ 7 ≤ sc.T ^ 7 * sc.T ^ 2 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left w944431 w037889
    rw [w754179]; linarith
  · rw [w754179, hθ, w472162]
    linarith

end w920300.v599355.w457763
