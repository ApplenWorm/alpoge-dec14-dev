module
public import P.M76998

@[expose] public section

namespace w387988

open w351061 Real

private theorem w544236 (W : WeierstrassCurve ℤ) :
    |W.Δ| ≤ max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
  have hc : 1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := W.c_relation
  have ha : |W.c₄ ^ 3| = |W.c₄| ^ 3 := abs_pow _ _
  have h3 := le_abs_self (W.c₄ ^ 3)
  have h4 := neg_abs_le (W.c₄ ^ 3)
  have w911673 := sq_nonneg W.c₆
  have m1 := le_max_left (|W.c₄| ^ 3) (W.c₆ ^ 2)
  have w066881 := le_max_right (|W.c₄| ^ 3) (W.c₆ ^ 2)
  rw [ha] at h3 h4
  rw [abs_le]
  constructor <;> linarith

private theorem w561284 (W : WeierstrassCurve ℤ) :
    w019674 (W.map (Int.castRingHom ℂ)) = ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) := by
  simp only [w019674, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, eq_intCast,
    Complex.norm_intCast]
  push_cast
  rw [sq_abs]

private theorem w105213 (W : WeierstrassCurve ℤ) :
    ‖(W.map (Int.castRingHom ℂ)).Δ‖ = ((|W.Δ| : ℤ) : ℝ) := by
  rw [WeierstrassCurve.map_Δ, eq_intCast, Complex.norm_intCast]
  push_cast
  rfl

private theorem w535053 {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    log (1 + t) ≤ ε * (1 + t) - 1 - log ε := by
  have h := log_le_sub_one_of_pos (mul_pos hε (by linarith : (0 : ℝ) < 1 + t))
  rw [log_mul hε.ne' (by linarith)] at h
  linarith

private theorem w219852 (w285542 : w001507) (C₀ : ℝ)
    (hC₀ : ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 →
      w019722 W ≤ C₀ * w019674 W ^ (-(1 / 6 : ℝ)) * (1 + log (w019674 W / ‖W.Δ‖)))
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 ≤ log (w019674 (W.map (Int.castRingHom ℂ))) ∧
      log (w019674 (W.map (Int.castRingHom ℂ))) / 12 - 1 / 2 * log C₀ -
          1 / 2 * log (1 + log (w019674 (W.map (Int.castRingHom ℂ)))) ≤
        w217776 W := by
  have hM := w544236 W
  have w289730 : (1 : ℤ) ≤ |W.Δ| := Int.one_le_abs hΔ
  have w329909 := w561284 W
  have w072167 := w105213 W
  unfold w217776
  set w476770 := W.map (Int.castRingHom ℂ) with w506240
  set S := w019674 w476770 with hS
  have hS1 : 1 ≤ S := by rw [w329909]; exact_mod_cast w289730.trans hM
  have hS0 : 0 < S := by linarith
  have w404556 : 1 ≤ ‖w476770.Δ‖ := by rw [w072167]; exact_mod_cast w289730
  have w973945 : ‖w476770.Δ‖ ≤ S := by rw [w072167, w329909]; exact_mod_cast hM
  have w018160 : w476770.Δ ≠ 0 := by
    intro h
    rw [h, norm_zero] at w404556
    linarith
  have hp : 0 < S ^ (-(1 / 6 : ℝ)) := rpow_pos_of_pos hS0 _
  have w671926 : 0 < w019722 w476770 := lt_of_lt_of_le hp (w285542 w476770 w018160)
  have hs0 : 0 ≤ log S := log_nonneg hS1
  have w094685 : 1 ≤ S / ‖w476770.Δ‖ := by rw [le_div_iff₀ (by linarith)]; linarith
  have w190203 : 0 ≤ log (S / ‖w476770.Δ‖) := log_nonneg w094685
  have hqs : log (S / ‖w476770.Δ‖) ≤ log S := log_le_log (by linarith) (div_le_self hS0.le w404556)
  have w020695 := hC₀ w476770 w018160
  have w819175 : 0 < C₀ := by
    by_contra hlt
    have hneg : C₀ ≤ 0 := not_lt.mp hlt
    have : C₀ * S ^ (-(1 / 6 : ℝ)) * (1 + log (S / ‖w476770.Δ‖)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg hp.le) (by linarith)
    linarith
  have w826553 : log (w019722 w476770) ≤ log C₀ + -(1 / 6) * log S + log (1 + log S) := by
    calc log (w019722 w476770) ≤ log (C₀ * S ^ (-(1 / 6 : ℝ)) * (1 + log (S / ‖w476770.Δ‖))) :=
          log_le_log w671926 w020695
      _ = log C₀ + -(1 / 6) * log S + log (1 + log (S / ‖w476770.Δ‖)) := by
          rw [log_mul (mul_pos w819175 hp).ne' (by linarith), log_mul w819175.ne' hp.ne',
            log_rpow hS0]
      _ ≤ log C₀ + -(1 / 6) * log S + log (1 + log S) := by
          have := log_le_log (by linarith) (by linarith : 1 + log (S / ‖w476770.Δ‖) ≤ 1 + log S)
          linarith
  exact ⟨hs0, by linarith⟩

private theorem w640809 (W : WeierstrassCurve ℤ) (c : ℕ) (hc : 0 < c)
    (w148024 : (c : ℤ) ^ 2 ≤ 2 * |W.c₄|) :
    6 * log c - log 8 ≤ log (w019674 (W.map (Int.castRingHom ℂ))) := by
  have w329909 := w561284 W
  have hcR : ((c : ℝ)) ^ 2 ≤ 2 * |(W.c₄ : ℝ)| := by exact_mod_cast w148024
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have w911673 : ((c : ℝ) ^ 2) ^ 3 ≤ (2 * |(W.c₄ : ℝ)|) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hcR 3
  have hm : |(W.c₄ : ℝ)| ^ 3 ≤ w019674 (W.map (Int.castRingHom ℂ)) := by
    rw [w329909]
    have := le_max_left (|W.c₄| ^ 3) (W.c₆ ^ 2)
    exact_mod_cast this
  have hle : (c : ℝ) ^ 6 ≤ 8 * w019674 (W.map (Int.castRingHom ℂ)) := by
    have : ((c : ℝ) ^ 2) ^ 3 = (c : ℝ) ^ 6 := by ring
    have h2 : (2 * |(W.c₄ : ℝ)|) ^ 3 = 8 * |(W.c₄ : ℝ)| ^ 3 := by ring
    linarith
  have hS0 : 0 < w019674 (W.map (Int.castRingHom ℂ)) := by
    have : 0 < (c : ℝ) ^ 6 := by positivity
    linarith
  have := log_le_log (by positivity) hle
  rw [log_pow, log_mul (by norm_num) hS0.ne'] at this
  push_cast at this
  linarith

theorem w894124 : w223162 := by
  intro w815771 w285542 hUp η hη a b c ha hb hab habc
  set ε : ℝ := η / (6 * (2 + η)) with hε
  have hε0 : 0 < ε := by positivity
  set K : ℝ := 1 / 2 * log (1152 * π) + ε / 2 - 1 / 2 - 1 / 2 * log ε with hK
  obtain ⟨W, hΔ, w159613, -, w148024, w500537⟩ := w815771 a b c ha hb hab habc
  refine ⟨W, hΔ, w159613, w500537, ?_⟩
  obtain ⟨hs0, hh⟩ := w219852 w285542 (1152 * π) hUp W hΔ
  have hc : 0 < c := by omega
  have w234599 := w640809 W c hc w148024
  set t := log (w019674 (W.map (Int.castRingHom ℂ))) with ht
  have hl := w535053 hε0 hs0
  have hk : (2 + η) * (1 / 12 - ε / 2) = 1 / 6 := by
    rw [hε]
    field_simp
    ring
  have w745081 : (1 / 12 - ε / 2) * t - K ≤ w217776 W := by
    rw [hK]
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left w745081 (by linarith : (0 : ℝ) ≤ 2 + η)
  have heq : (2 + η) * ((1 / 12 - ε / 2) * t - K) = t / 6 - (2 + η) * K := by
    rw [mul_sub, ← mul_assoc, hk]
    ring
  rw [heq] at hmul
  linarith

end w387988
