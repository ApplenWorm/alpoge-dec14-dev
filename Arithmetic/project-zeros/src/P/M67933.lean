module
public import P.M03453
public import P.M19487

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w210008

open w883580 w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v468098 w920300.w651662

theorem w066339 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U w683295 US zc : ℝ},
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, w021946 β r < (P : ℕ) ∧ 3 * w841399 h ≤ ((P : ℕ) : ℝ) * 2 ∧ 2 ≤ h * Real.exp (k₀ * η) ∧
      (∀ μ : ℝ, h * Real.exp (k₀ * η) < μ → μ ≤ 3 * h → μ ∈ v383305 (P : ℕ)) ∧
      Real.exp (w517947 η * η) ≤ 3 ∧ (sc.n : ℝ) * Real.log (P : ℕ) ≤ Θ ∧
      2 * ((Fintype.card (w386538 Φ β r) : ℝ) + 1) * Real.sqrt (w739605 (P : ℕ) (w021946 β r) sc.n) ≤
        w648824.v670591 sc 1 * (3 * w841399 h * w288658 β r) := by
  refine ⟨10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc hN hR P hP
  have hE := hR.env
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w735590 : (0 : ℝ) < sc.T := by linarith
  have hβ := hN.w751549
  have w133326 : 0 < h := hN.h_pos
  have hη := hN.w890138
  have w758833 : (20 : ℝ) ≤ Θ := by
    have h1 : (20 : ℝ) ≤ 1 / β := by
      rw [le_div_iff₀ hβ]
      linarith [hN.w496059]
    linarith [hR.w146718]
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w671688 : Θ ≤ sc.T := (le_self_pow₀ w650868 (by norm_num : (10 : ℕ) ≠ 0)).trans hE.w412723
  have w112154 : sc.T ^ 10 ≤ h := hE.w935568
  have w570205 : sc.T ≤ h := (le_self_pow₀ w857782 (by norm_num : (10 : ℕ) ≠ 0)).trans w112154
  have w306346 : 1 ≤ h * sc.T := by nlinarith
  have w597920 : h * sc.T ≤ sc.lo := (le_self_pow₀ w306346 (by norm_num : (10 : ℕ) ≠ 0)).trans hE.w406919
  have w715732 : h * 100 ≤ h * sc.T := mul_le_mul_of_nonneg_left w879478 w133326.le
  have w191897 : sc.lo ≤ ((P : ℕ) : ℝ) := by
    have := (sc.w694196 P hP).1
    exact_mod_cast this
  have w768970 : ((P : ℕ) : ℝ) ≤ sc.Y := by
    have := (sc.w694196 P hP).2
    exact_mod_cast this
  have w431344 : h * 100 ≤ ((P : ℕ) : ℝ) := by linarith
  have hEpos : 0 < Real.exp (k₀ * η) := Real.exp_pos _
  have w004449 : Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have w460386 : 1 ≤ Real.exp (k₀ * η) * sc.T := by
    calc (1 : ℝ) = Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) := w004449.symm
      _ ≤ Real.exp (k₀ * η) * sc.T :=
        mul_le_mul_of_nonneg_left (hR.w419725.trans w671688) hEpos.le
  have w944431 : sc.T * sc.T ≤ h := by
    have := pow_le_pow_right₀ w857782 (show 2 ≤ 10 by norm_num)
    nlinarith
  have w800715 : sc.T ≤ h * Real.exp (k₀ * η) := by
    calc sc.T = sc.T * 1 := (mul_one _).symm
      _ ≤ sc.T * (Real.exp (k₀ * η) * sc.T) := mul_le_mul_of_nonneg_left w460386 w735590.le
      _ = (sc.T * sc.T) * Real.exp (k₀ * η) := by ring
      _ ≤ h * Real.exp (k₀ * η) := mul_le_mul_of_nonneg_right w944431 hEpos.le
  have w011886 : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ Θ := by
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by linarith
    have := Real.log_le_log hP0 w768970
    exact (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)).trans hE.w848283
  refine ⟨?_, ?_, by linarith, ?_, ?_, w011886, ?_⟩
  · have : ((w021946 β r : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by linarith [hR.w776342]
    exact_mod_cast this
  · unfold w841399
    linarith
  · intro μ h1 h2
    rw [w.w012600.1]
    exact ⟨by linarith, by linarith⟩
  · have w887682 : η ≤ 1 / 2000 := by linarith [hN.w551512, hN.w496059]
    have hk : ((w517947 η : ℤ) : ℝ) *  η ≤ Real.log 2 + η := by
      have hc := Int.ceil_lt_add_one   (Real.log 2 / η)
      unfold w517947
      calc ((⌈Real.log 2 / η⌉ : ℤ)     : ℝ) * η ≤ (Real.log 2 / η + 1) * η :=
            mul_le_mul_of_nonneg_right hc.le hη.le
        _ = Real.log 2 + η := by rw    [add_mul, div_mul_cancel₀ _ hη.ne', one_mul]
    have w354342 : Real.exp η ≤ 1 + 2  * η := by
      have habs := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; linarith)
      rw [abs_of_pos hη] at habs
      linarith [le_abs_self (Real.exp  η - 1)]
    calc Real.exp (((w517947 η : ℤ) :  ℝ) * η) ≤ Real.exp (Real.log 2 + η) := Real.exp_le_exp.2 hk
      _ = 2 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 3 := by linarith
  ·
    have hM : (Fintype.card (w386538 Φ β r) : ℝ) ≤ sc.T := by
      have h1 := Real.rpow_le_rpow_of_exponent_le w857782 (show (1 / 100000 : ℝ) ≤ 1 by norm_num)
      rw [Real.rpow_one] at h1
      exact hR.card_le.trans h1
    have w544917 : ((w021946 β r : ℕ) : ℝ) ≤ sc.T := hR.w776342.trans w671688
    have w993088 : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
    have w614644 : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := w011886.trans w671688
    have w032394 : w739605 (P : ℕ) (w021946 β r) sc.n ≤ (2 * sc.T ^ 2) ^ 2 := by
      have e : w739605 (P : ℕ) (w021946 β r) sc.n =
          (((w021946 β r : ℕ) : ℝ) + 1) * ((w021946 β r : ℕ) : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) := by
        unfold w739605
        push_cast
        ring
      have h0 : (0 : ℝ) ≤ ((w021946 β r : ℕ) : ℝ) := Nat.cast_nonneg _
      have hA : (((w021946 β r : ℕ) : ℝ) + 1) * ((w021946 β r : ℕ) : ℝ) ^ 2 ≤ (2 * sc.T) * sc.T ^ 2 := by
        have h3 : ((w021946 β r : ℕ) : ℝ) + 1 ≤ 2 * sc.T := by linarith
        have h4 : ((w021946 β r : ℕ) : ℝ) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ h0 w544917 2
        exact mul_le_mul h3 h4 (by positivity) (by linarith)
      rw [e]
      calc _ ≤ (2 * sc.T) * sc.T ^ 2 * sc.T := mul_le_mul hA w614644 w993088 (by positivity)
        _ = 2 * sc.T ^ 4 := by ring
        _ ≤ 4 * sc.T ^ 4 := by linarith [pow_pos w735590 4]
        _ = (2 * sc.T ^ 2) ^ 2 := by ring
    have hs : Real.sqrt (w739605 (P : ℕ) (w021946 β r) sc.n) ≤ 2 * sc.T ^ 2 := by
      calc Real.sqrt (w739605 (P : ℕ) (w021946 β r) sc.n) ≤ Real.sqrt ((2 * sc.T ^ 2) ^ 2) := Real.sqrt_le_sqrt w032394
        _ = 2 * sc.T ^ 2 := Real.sqrt_sq (by positivity)
    have hM1 : (Fintype.card (w386538 Φ β r) : ℝ) + 1 ≤ 2 * sc.T := by linarith
    have hLHS : 2 * ((Fintype.card (w386538 Φ β r) : ℝ) + 1) * Real.sqrt (w739605 (P : ℕ) (w021946 β r) sc.n) ≤
        8 * sc.T ^ 3 := by
      calc 2 * ((Fintype.card (w386538 Φ β r) : ℝ) + 1) * Real.sqrt (w739605 (P : ℕ) (w021946 β r) sc.n)
          ≤ 2 * (2 * sc.T) * (2 * sc.T ^ 2) :=
            mul_le_mul (by linarith) hs (Real.sqrt_nonneg _) (by linarith)
        _ = 8 * sc.T ^ 3 := by ring
    have w037412 : sc.T⁻¹ ≤ w648824.v670591 sc 1 := by
      unfold w648824.v670591
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    have w653026 : (1 : ℝ) ≤ ((w288658 β r : ℕ) : ℝ) := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hN.w879364
      unfold w288658
      push_cast
      linarith [(Nat.cast_nonneg (w021946 β r) : (0 : ℝ) ≤ _)]
    have w911673 : (2 : ℝ) ≤ sc.T ^ 6 := by
      have := pow_le_pow_right₀ w857782 (show 1 ≤ 6 by norm_num)
      rw [pow_one] at this
      linarith
    have w182484 : 2 * sc.T ^ 4 ≤ h := by
      calc 2 * sc.T ^ 4 ≤ sc.T ^ 6 * sc.T ^ 4 := mul_le_mul_of_nonneg_right w911673 (by positivity)
        _ = sc.T ^ 10 := by ring
        _ ≤ h := w112154
    have hmid : 8 * sc.T ^ 3 ≤ sc.T⁻¹ * (4 * h) := by
      rw [← div_eq_inv_mul, le_div_iff₀ w735590]
      nlinarith
    have hA : 4 * h ≤ 3 * w841399 h * ((w288658 β r : ℕ) : ℝ) := by
      have : h * 1 ≤ h * ((w288658 β r : ℕ) : ℝ) := mul_le_mul_of_nonneg_left w653026 w133326.le
      unfold w841399
      nlinarith
    have w801486 : 0 ≤ w648824.v670591 sc 1 := by
      unfold w648824.v670591
      exact Real.rpow_nonneg w735590.le _
    calc _ ≤ 8 * sc.T ^ 3 := hLHS
      _ ≤ sc.T⁻¹ * (4 * h) := hmid
      _ ≤ w648824.v670591 sc 1 * (3 * w841399 h * ((w288658 β r : ℕ) : ℝ)) :=
        mul_le_mul w037412 hA (by linarith) w801486

end w920300.v468098.w210008
