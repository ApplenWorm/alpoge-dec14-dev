module
public import P.M18183

@[expose] public section

noncomputable section

namespace w920300.Base.w013444.w306008

open w883580 w920300

variable {C₀ C w915899 ϑ B : ℝ} {K ce : ℕ} {x : ℝ} {sc : w816080} {h ε Θ : ℝ} {n κ w625294 N : ℕ}
  (H : w306008 C₀ C w915899 ϑ B K ce x sc h ε Θ n κ w625294 N)
include H

theorem w420102 : Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
    (C * n ^ 3 * Real.sqrt (ε * κ) + C * w648824.v670591 sc 9)) ≤
    w096699 C₀ C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by
  have hk := H.w996954
  have hn := H.w098468
  have hl := H.w779671
  have hε0 := H.v045555
  have hC := H.hC
  have hq : 1 ≤ ((n : ℝ) + 1) * n * Real.log n :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hn) hl
  have hL : Real.log ε⁻¹ + 2 ≤ (2 * C₀ + 10) * Real.log n := by rw [H.w573798]; nlinarith
  have hA : Real.sqrt N * Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) ≤
      Real.sqrt (2 * C₀ + 10) * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg N),
      ← Real.sqrt_mul (show (0 : ℝ) ≤ 2 * C₀ + 10 by linarith [H.hC₀])]
    apply Real.sqrt_le_sqrt
    have hp : 0 ≤ (κ : ℝ) * N * (n + 1) * n := by positivity
    calc (N : ℝ) * ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2))
        = ((κ : ℝ) * N * (n + 1) * n) * (Real.log ε⁻¹ + 2) := by ring
      _ ≤ ((κ : ℝ) * N * (n + 1) * n) * ((2 * C₀ + 10) * Real.log n) := mul_le_mul_of_nonneg_left hL hp
      _ = (2 * C₀ + 10) * ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by ring
  have w911673 : (n : ℝ) ^ 6 * ε ≤ 1 := by
    have hr := H.w137635
    have hr1 := H.w510436
    rw [H.w090123, div_pow, ← mul_div_assoc, div_le_one (pow_pos (pow_pos H.w054410 4) 2)]
    calc (n : ℝ) ^ 6 * ((n : ℝ) ^ (-C₀)) ^ 2 ≤ (n : ℝ) ^ 6 * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hr.le hr1) (by positivity)
      _ = (n : ℝ) ^ 6 := by ring
      _ ≤ ((n : ℝ) ^ 4) ^ 2 := by rw [← pow_mul]; exact pow_le_pow_right₀ hn (by norm_num)
  have w215666 : (κ : ℝ) * N ≤ (κ : ℝ) * N * (n + 1) * n * Real.log n := by
    calc (κ : ℝ) * N = (κ : ℝ) * N * 1 := by ring
      _ ≤ (κ : ℝ) * N * (((n : ℝ) + 1) * n * Real.log n) := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = (κ : ℝ) * N * (n + 1) * n * Real.log n := by ring
  have hB : Real.sqrt N * (n : ℝ) ^ 3 * Real.sqrt (ε * κ) ≤
      Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N),
      Real.sq_sqrt (mul_nonneg hε0.le (Nat.cast_nonneg κ))]
    calc (N : ℝ) * ((n : ℝ) ^ 3) ^ 2 * (ε * κ) = ((n : ℝ) ^ 6 * ε) * ((κ : ℝ) * N) := by ring
      _ ≤ 1 * ((κ : ℝ) * N) := mul_le_mul_of_nonneg_right w911673 (by positivity)
      _ ≤ _ := by rw [one_mul]; exact w215666
  have hNX : (N : ℝ) ≤ (κ : ℝ) * N * (n + 1) * n * Real.log n := by
    have : (1 : ℝ) ≤ κ * (((n : ℝ) + 1) * n * Real.log n) := one_le_mul_of_one_le_of_one_le hk hq
    calc (N : ℝ) = N * 1 := by ring
      _ ≤ N * ((κ : ℝ) * (((n : ℝ) + 1) * n * Real.log n)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = (κ : ℝ) * N * (n + 1) * n * Real.log n := by ring
  have hC' : Real.sqrt N * (C * w648824.v670591 sc 9) ≤ C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by
    calc Real.sqrt N * (C * w648824.v670591 sc 9) ≤ Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) * (C * 1) :=
          mul_le_mul (Real.sqrt_le_sqrt hNX) (mul_le_mul_of_nonneg_left H.w909758 hC.le)
            (mul_nonneg hC.le H.w354834) (Real.sqrt_nonneg _)
      _ = C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by ring
  calc Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
      (C * n ^ 3 * Real.sqrt (ε * κ) + C * w648824.v670591 sc 9))
      = Real.sqrt N * Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
        C * (Real.sqrt N * (n : ℝ) ^ 3 * Real.sqrt (ε * κ)) + Real.sqrt N * (C * w648824.v670591 sc 9) := by ring
    _ ≤ Real.sqrt (2 * C₀ + 10) * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) +
        C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) +
        C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) :=
      add_le_add (add_le_add hA (mul_le_mul_of_nonneg_left hB hC.le)) hC'
    _ = w096699 C₀ C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by unfold w096699; ring

theorem w671745 : 1 ≤ Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
    (C * n ^ 3 * Real.sqrt (ε * κ) + C * w648824.v670591 sc 9) + C * sc.T ^ (-(49 / 50 : ℝ)) := by
  have hk := H.w996954
  have hn := H.w098468
  have hl : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg H.w963856
  have h1 : 1 ≤ Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) := by
    rw [Real.one_le_sqrt]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hk (by linarith)) hn) (by linarith)
  have h2 : 0 ≤ C * n ^ 3 * Real.sqrt (ε * κ) :=
    mul_nonneg (mul_nonneg H.hC.le (by positivity)) (Real.sqrt_nonneg _)
  have h3 : 0 ≤ C * w648824.v670591 sc 9 := mul_nonneg H.hC.le H.w354834
  have h4 : 0 ≤ C * sc.T ^ (-(49 / 50 : ℝ)) :=
    mul_nonneg H.hC.le (Real.rpow_nonneg (by linarith [H.w501820]) _)
  linarith

theorem v050269 : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log w625294 + n + Real.log ((κ : ℝ) * n))) +
    sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤
    w909082 C₀ C w915899 * h * ((κ : ℝ) * N * (n + 1)) * n ^ 2 * Real.log n := by
  have w767044 : (0 : ℝ) ≤ h := by linarith [H.w398418]
  have hC := H.hC
  have hk := H.w996954
  have hn := H.w098468
  have hl := H.w779671
  have hN := H.w732675
  have h3 : 0 < w225737 C₀ w915899 := by unfold w225737; have := abs_nonneg w915899; linarith [H.hC₀]
  have hM1 : (1 : ℝ) ≤ (κ : ℝ) * N * (n + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk hN) (by linarith)
  have hW : (1 : ℝ) ≤ (κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ hn)) hl
  have hP : 0 ≤ C * h * ((κ : ℝ) * N * (n + 1)) * n :=
    mul_nonneg (mul_nonneg (mul_nonneg hC.le w767044) (by positivity)) (by positivity)
  have s1 : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log w625294 + n + Real.log ((κ : ℝ) * n))) ≤
      C * w225737 C₀ w915899 * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := by
    calc (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log w625294 + n + Real.log ((κ : ℝ) * n)))
        = C * h * ((κ : ℝ) * N * (n + 1)) * n * (Real.log w625294 + n + Real.log ((κ : ℝ) * n)) := by ring
      _ ≤ C * h * ((κ : ℝ) * N * (n + 1)) * n * (w225737 C₀ w915899 * n * Real.log n) :=
        mul_le_mul_of_nonneg_left H.w945996 hP
      _ = C * w225737 C₀ w915899 * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := by ring
  have s2 : sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ 1 * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := by
    rw [one_mul]; exact H.w148146.trans (le_mul_of_one_le_right w767044 hW)
  have w512847 : 0 ≤ h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n) := mul_nonneg w767044 (by linarith)
  have hc : C * w225737 C₀ w915899 + 1 ≤ w909082 C₀ C w915899 := by unfold w909082; nlinarith [sq_nonneg (w096699 C₀ C)]
  calc _ ≤ C * w225737 C₀ w915899 * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) +
        1 * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := add_le_add s1 s2
    _ = (C * w225737 C₀ w915899 + 1) * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := by ring
    _ ≤ w909082 C₀ C w915899 * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := mul_le_mul_of_nonneg_right hc w512847
    _ = _ := by ring

theorem w206733 : w913781 C₀ C ϑ B * Real.log n ≤ n := by
  have hC := H.hC
  have hb : 0 ≤ |B| / ϑ := div_nonneg (abs_nonneg B) H.w370961.le
  have w344415 := Real.sqrt_nonneg (2 * C₀ + 10)
  have h4 : 0 ≤ w913781 C₀ C ϑ B := by
    unfold w913781 w096699; exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have w143865 : (0 : ℝ) ≤ n := H.w054410.le
  have w463900 : Real.log n ≤ 2 * Real.sqrt n := by
    have := Real.log_le_rpow_div w143865 (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.sqrt_eq_rpow]; linarith
  have hs : 2 * w913781 C₀ C ϑ B ≤ Real.sqrt n := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    have := H.w607361; nlinarith
  calc w913781 C₀ C ϑ B * Real.log n ≤ w913781 C₀ C ϑ B * (2 * Real.sqrt n) := mul_le_mul_of_nonneg_left w463900 h4
    _ = (2 * w913781 C₀ C ϑ B) * Real.sqrt n := by ring
    _ ≤ Real.sqrt n * Real.sqrt n := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    _ = n := Real.mul_self_sqrt w143865

theorem v351515 : 10 * Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
    (C * n ^ 3 * Real.sqrt (ε * κ) + C * w648824.v670591 sc 9) + C * sc.T ^ (-(49 / 50 : ℝ)) + 1) * Real.log sc.T ≤
    (n : ℝ) ^ 2 * Real.sqrt ((κ : ℝ) * N * (n + 1)) := by
  have hN := H.w732675
  have hn := H.w098468
  have hk := H.w996954
  have hC := H.hC
  have hM1 : (N : ℝ) ≤ (κ : ℝ) * N * (n + 1) := by
    calc (N : ℝ) = 1 * N * 1 := by ring
      _ ≤ (κ : ℝ) * N * (n + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hk (by positivity)) (by linarith) (by norm_num) (by positivity)
  have w646646 : (0 : ℝ) ≤ (κ : ℝ) * N * (n + 1) := by positivity
  have e1 : Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) =
      Real.sqrt ((κ : ℝ) * N * (n + 1)) * Real.sqrt (n * Real.log n) := by
    rw [← Real.sqrt_mul w646646]; congr 1; ring
  have hnl : Real.sqrt (n * Real.log n) ≤ n :=
    calc Real.sqrt (n * Real.log n) ≤ Real.sqrt ((n : ℝ) * n) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left H.w578708 (by linarith))
      _ = n := Real.sqrt_mul_self (by linarith)
  have w597482 : 0 ≤ Real.sqrt ((κ : ℝ) * N * (n + 1)) := Real.sqrt_nonneg _
  have w381300 : Real.sqrt N ≤ Real.sqrt ((κ : ℝ) * N * (n + 1)) := Real.sqrt_le_sqrt hM1
  have ho : C * sc.T ^ (-(49 / 50 : ℝ)) ≤ C := by
    have : sc.T ^ (-(49 / 50 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos H.w501820 (by norm_num)
    nlinarith
  have w116903 : 0 ≤ C * sc.T ^ (-(49 / 50 : ℝ)) :=
    mul_nonneg hC.le (Real.rpow_nonneg (by linarith [H.w501820]) _)
  have h2 : 0 ≤ w096699 C₀ C := by unfold w096699; have := Real.sqrt_nonneg (2 * C₀ + 10); linarith
  have a1 : Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
      (C * n ^ 3 * Real.sqrt (ε * κ) + C * w648824.v670591 sc 9)) ≤
      w096699 C₀ C * (Real.sqrt ((κ : ℝ) * N * (n + 1)) * n) := by
    refine H.w420102.trans ?_
    rw [e1]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnl w597482) h2
  have a2 : Real.sqrt N * (C * sc.T ^ (-(49 / 50 : ℝ)) + 1) ≤ Real.sqrt ((κ : ℝ) * N * (n + 1)) * (C + 1) :=
    mul_le_mul w381300 (by linarith) (by linarith) w597482
  have a3 : Real.sqrt ((κ : ℝ) * N * (n + 1)) * (C + 1) ≤ (C + 1) * n * Real.sqrt ((κ : ℝ) * N * (n + 1)) := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ C + 1) w597482) (by linarith : (0 : ℝ) ≤ n - 1)]
  have w137697 : Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
      (C * n ^ 3 * Real.sqrt (ε * κ) + C * w648824.v670591 sc 9) + C * sc.T ^ (-(49 / 50 : ℝ)) + 1) ≤
      (w096699 C₀ C + C + 1) * n * Real.sqrt ((κ : ℝ) * N * (n + 1)) := by
    have := add_le_add a1 a2
    nlinarith
  have w662980 : 0 ≤ Real.log sc.T := Real.log_nonneg H.w501820
  have hK : 10 * (w096699 C₀ C + C + 1) * Real.log sc.T ≤ n := by
    have hp : 0 ≤ 10 * (w096699 C₀ C + C + 1) := by linarith
    have w308160 : 0 ≤ Real.log n := by linarith [H.w779671]
    calc 10 * (w096699 C₀ C + C + 1) * Real.log sc.T ≤ 10 * (w096699 C₀ C + C + 1) * (|B| / ϑ * Real.log n) :=
          mul_le_mul_of_nonneg_left H.w394508 hp
      _ ≤ 10 * (w096699 C₀ C + C + 1) * ((|B| / ϑ + 1) * Real.log n) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hp
      _ = w913781 C₀ C ϑ B * Real.log n := by unfold w913781; ring
      _ ≤ n := H.w206733
  calc _ = 10 * Real.log sc.T * (Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
        (C * n ^ 3 * Real.sqrt (ε * κ) + C * w648824.v670591 sc 9) + C * sc.T ^ (-(49 / 50 : ℝ)) + 1)) := by ring
    _ ≤ 10 * Real.log sc.T * ((w096699 C₀ C + C + 1) * n * Real.sqrt ((κ : ℝ) * N * (n + 1))) :=
        mul_le_mul_of_nonneg_left w137697 (by linarith)
    _ = (10 * (w096699 C₀ C + C + 1) * Real.log sc.T) * (n * Real.sqrt ((κ : ℝ) * N * (n + 1))) := by ring
    _ ≤ n * (n * Real.sqrt ((κ : ℝ) * N * (n + 1))) :=
        mul_le_mul_of_nonneg_right hK (mul_nonneg (by linarith) w597482)
    _ = (n : ℝ) ^ 2 * Real.sqrt ((κ : ℝ) * N * (n + 1)) := by ring

theorem w595755 : Real.sqrt N * (C * sc.T ^ (-(49 / 50 : ℝ))) + 1 / sc.T ≤ sc.T ^ (-(4 / 5 : ℝ)) := by
  have hT := H.w501820
  have w404670 : 0 < sc.T := by linarith
  have hC := H.hC
  have hN : (N : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by linarith [H.w602064, H.w732675]
  have hsN : Real.sqrt N ≤ sc.T ^ (1 / 200 : ℝ) := by
    calc Real.sqrt N ≤ Real.sqrt (sc.T ^ (1 / 100 : ℝ)) := Real.sqrt_le_sqrt hN
      _ = sc.T ^ (1 / 200 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul w404670.le]; norm_num
  have e1 : sc.T ^ (1 / 200 : ℝ) * sc.T ^ (-(49 / 50 : ℝ)) = sc.T ^ (-(39 / 40 : ℝ)) := by
    rw [← Real.rpow_add w404670]; norm_num
  have e2 : 1 / sc.T ≤ sc.T ^ (-(39 / 40 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have w694113 : sc.T ^ (-(4 / 5 : ℝ)) = sc.T ^ (7 / 40 : ℝ) * sc.T ^ (-(39 / 40 : ℝ)) := by
    rw [← Real.rpow_add w404670]; norm_num
  have w821773 : C + 1 ≤ sc.T ^ (7 / 40 : ℝ) :=
    H.hxC.trans (Real.rpow_le_rpow (by linarith [H.w740938]) H.w351706 (by norm_num))
  have hp : 0 ≤ sc.T ^ (-(39 / 40 : ℝ)) := Real.rpow_nonneg w404670.le _
  have hq : 0 ≤ sc.T ^ (-(49 / 50 : ℝ)) := Real.rpow_nonneg w404670.le _
  calc Real.sqrt N * (C * sc.T ^ (-(49 / 50 : ℝ))) + 1 / sc.T
      ≤ sc.T ^ (1 / 200 : ℝ) * (C * sc.T ^ (-(49 / 50 : ℝ))) + sc.T ^ (-(39 / 40 : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_right hsN (mul_nonneg hC.le hq)) e2
    _ = (C + 1) * sc.T ^ (-(39 / 40 : ℝ)) := by rw [← e1]; ring
    _ ≤ sc.T ^ (7 / 40 : ℝ) * sc.T ^ (-(39 / 40 : ℝ)) := mul_le_mul_of_nonneg_right w821773 hp
    _ = sc.T ^ (-(4 / 5 : ℝ)) := w694113.symm

theorem v798563 : Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
    (C * n ^ 3 * Real.sqrt (ε * κ) + C * w648824.v670591 sc 9)) ≤
    Real.sqrt (w909082 C₀ C w915899 * ((κ : ℝ) * N * (n + 1)) * n * Real.log n) := by
  refine H.w420102.trans ?_
  have hC := H.hC
  have h2 : 0 ≤ w096699 C₀ C := by unfold w096699; have := Real.sqrt_nonneg (2 * C₀ + 10); linarith
  have w308160 : 0 ≤ Real.log n := by linarith [H.w779671]
  have w966046 : 0 ≤ (κ : ℝ) * N * (n + 1) * n * Real.log n := mul_nonneg (by positivity) w308160
  have h3 : 0 < w225737 C₀ w915899 := by unfold w225737; have := abs_nonneg w915899; linarith [H.hC₀]
  have hc : w096699 C₀ C ^ 2 ≤ w909082 C₀ C w915899 := by
    unfold w909082; have := mul_pos hC h3; linarith
  calc w096699 C₀ C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n)
      = Real.sqrt (w096699 C₀ C ^ 2 * ((κ : ℝ) * N * (n + 1) * n * Real.log n)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2]
    _ ≤ Real.sqrt (w909082 C₀ C w915899 * ((κ : ℝ) * N * (n + 1) * n * Real.log n)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hc w966046)
    _ = _ := by congr 1; ring

theorem w418468 : (C * n ^ 3 * Real.sqrt (ε * κ) + C * w648824.v670591 sc 9) / Real.sqrt ((κ : ℝ) * (n + 1)) ≤
    (n : ℝ) ^ (-C₀) := by
  have hk := H.w996954
  have hn := H.w098468
  have hC := H.hC
  have hε0 := H.v045555
  have hr := H.w137635
  have hr1 := H.w510436
  have heq := H.w090123
  have w929843 := H.w929843
  obtain ⟨ρ, hρ⟩ : ∃ ρ, (n : ℝ) ^ (-C₀) = ρ := ⟨_, rfl⟩
  rw [hρ] at heq hr hr1 ⊢
  have hM : 0 < Real.sqrt ((κ : ℝ) * (n + 1)) := Real.sqrt_pos.mpr (by positivity)
  have w215941 : (κ : ℝ) ≤ κ * (n + 1) := le_mul_of_one_le_right (Nat.cast_nonneg κ) (by linarith)
  have a1 : Real.sqrt (ε * κ) ≤ Real.sqrt ε * Real.sqrt ((κ : ℝ) * (n + 1)) := by
    rw [← Real.sqrt_mul hε0.le]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left w215941 hε0.le)
  have a2 : ε⁻¹ ≤ Real.sqrt ((κ : ℝ) * (n + 1)) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    linarith [H.w156874]
  have w520164 : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos H.w054410 4
  have w211589 : Real.sqrt ε = ρ / (n : ℝ) ^ 4 := by
    rw [heq, Real.sqrt_sq (div_nonneg hr.le w520164.le)]
  have c0 : C * (n : ℝ) ^ 3 * (ρ / (n : ℝ) ^ 4) ≤ ρ / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ w520164 (by norm_num)]
    have : (2 * C) * ((n : ℝ) ^ 3 * ρ) ≤ n * ((n : ℝ) ^ 3 * ρ) :=
      mul_le_mul_of_nonneg_right w929843 (mul_pos (pow_pos H.w054410 3) hr).le
    nlinarith
  have w730907 : (n : ℝ) ≤ ((n : ℝ) ^ 4) ^ 2 := by
    rw [← pow_mul]; exact le_self_pow₀ hn (by norm_num)
  have c1 : C * ε ≤ ρ / 2 := by
    rw [heq, div_pow, mul_div_assoc', div_le_div_iff₀ (pow_pos w520164 2) (by norm_num)]
    have p1 : ρ ^ 2 ≤ ρ := by nlinarith
    have p2 : C * ρ ^ 2 * 2 ≤ 2 * C * ρ := by nlinarith
    have w042049 : 2 * C * ρ ≤ n * ρ := mul_le_mul_of_nonneg_right w929843 hr.le
    have w182631 : (n : ℝ) * ρ ≤ ((n : ℝ) ^ 4) ^ 2 * ρ := mul_le_mul_of_nonneg_right w730907 hr.le
    linarith
  have w747348 : C * (n : ℝ) ^ 3 * Real.sqrt (ε * κ) ≤ ρ / 2 * Real.sqrt ((κ : ℝ) * (n + 1)) :=
    calc C * (n : ℝ) ^ 3 * Real.sqrt (ε * κ) ≤ C * (n : ℝ) ^ 3 * (Real.sqrt ε * Real.sqrt ((κ : ℝ) * (n + 1))) :=
          mul_le_mul_of_nonneg_left a1 (mul_nonneg hC.le (by positivity))
      _ = (C * (n : ℝ) ^ 3 * (ρ / (n : ℝ) ^ 4)) * Real.sqrt ((κ : ℝ) * (n + 1)) := by rw [w211589]; ring
      _ ≤ ρ / 2 * Real.sqrt ((κ : ℝ) * (n + 1)) := mul_le_mul_of_nonneg_right c0 hM.le
  have d1 : 1 ≤ ε * Real.sqrt ((κ : ℝ) * (n + 1)) :=
    calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε0.ne').symm
      _ ≤ ε * Real.sqrt ((κ : ℝ) * (n + 1)) := mul_le_mul_of_nonneg_left a2 hε0.le
  have w583709 : C * w648824.v670591 sc 9 ≤ ρ / 2 * Real.sqrt ((κ : ℝ) * (n + 1)) :=
    calc C * w648824.v670591 sc 9 ≤ C * 1 := mul_le_mul_of_nonneg_left H.w909758 hC.le
      _ ≤ C * (ε * Real.sqrt ((κ : ℝ) * (n + 1))) := mul_le_mul_of_nonneg_left d1 hC.le
      _ = (C * ε) * Real.sqrt ((κ : ℝ) * (n + 1)) := by ring
      _ ≤ ρ / 2 * Real.sqrt ((κ : ℝ) * (n + 1)) := mul_le_mul_of_nonneg_right c1 hM.le
  rw [div_le_iff₀ hM]
  linarith

end w920300.Base.w013444.w306008
