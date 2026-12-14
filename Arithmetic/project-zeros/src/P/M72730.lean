module
public import P.M73266

@[expose] public section

noncomputable section
namespace w920300.w665743.w301885

theorem w142217 (CP ϑ w046811 A' h₀ B : ℝ) (cG cS w430135 : ℕ) (w370961 : 0 < ϑ) (w943180 : 12 ≤ w046811) (hh₀ : 2 * A' + 60 ≤ h₀)
    (w645461 : 1000 * (⌈A'⌉₊ + ⌈w046811⌉₊ + cG + cS + 20) ≤ w430135) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ T : ℝ, x ^ w430135 ≤ T →
      1 ≤ x ∧ 1 ≤ Real.log x ∧ 1 ≤ (n : ℝ) ∧ (n : ℝ) ≤ x ∧ 10 ^ 9 ≤ (n : ℝ) ^ 4 ∧
      2 * Real.log x ^ 3 / Real.log 2 ≤ n ∧ max CP 0 * Real.log x + 1 ≤ n ∧ |B| * Real.log x ≤ n ∧
      (cG : ℝ) + cS + 2 ≤ n ∧ 0 < T ∧ Real.log 5 ≤ Real.log T ∧
      T ^ (-(3 / 4 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) / 2 ∧ 2 * n * Real.log x ^ 3 ≤ T ^ (1 / 2000 : ℝ) ∧
      T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T ^ (1 / 1000 : ℝ) ∧
      2 * T ^ (1 / 2000 : ℝ) + ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) / 3 ∧
      12 * ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) ∧ T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T / 4 ∧
      x ^ w046811 * ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ T ^ (1 / 1000 : ℝ) ∧ ((n : ℝ) ^ 4) ^ 3 ≤ x ^ w046811 ∧
      2 * T ^ (-(3 / 4 : ℝ)) + T⁻¹ ≤ T ^ (-(7 / 10 : ℝ)) ∧
      ∀ η : ℝ, 0 < η → η ≤ x ^ (-h₀) →
        2 * x ^ (-(A' + 1)) + ((n : ℝ) ^ 4) ^ 6 * (T ^ (-(3 / 4 : ℝ)) + T ^ (-((1 / 3 : ℝ) ^ 5)) + Real.sqrt η) ≤
          x ^ (-A') := by
  obtain ⟨w502376, h5⟩ := w607686.w519862 ϑ w370961 0 0 ((10 : ℝ) ^ 9)
  obtain ⟨w891153, w911673⟩ := w607686.w519862 ϑ w370961 3 (2 / Real.log 2) 0
  obtain ⟨w927262, h7⟩ := w607686.w519862 ϑ w370961 1 (max CP 0) 1
  obtain ⟨w685821, w376869⟩ := w607686.w519862 ϑ w370961 1 |B| 0
  obtain ⟨w266810, w004267⟩ := w607686.w519862 ϑ w370961 0 0 ((cG : ℝ) + cS + 2)
  obtain ⟨w481398, h13⟩ := w607686.w459509 3 1 0
  obtain ⟨w775318, w428469⟩ := w607686.w459509 1 45000 0
  refine ⟨max (max (max 64 (Real.exp 1)) (max w502376 w891153)) (max (max w927262 w685821) (max w266810 (max w481398 w775318))), ?_⟩
  intro x hx n hxn hnx T hT
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨w008945, hex⟩, w443466, w579747⟩, ⟨w743545, w393059⟩, w052336, w572813, w388768⟩ := hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have w246520 : 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hex
  have hn1 : (1 : ℝ) ≤ n := (Real.one_le_rpow hx1 w370961.le).trans hxn
  have w719159 : (n : ℝ) ≤ x := hnx.trans (by
    calc x ^ (0.95 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x)
  have w143865 : (0 : ℝ) ≤ n := by linarith
  have w760360 : (10 : ℝ) ^ 9 ≤ (n : ℝ) ^ 4 := by
    have := h5 x w443466
    simp only [zero_mul, zero_add] at this
    exact (this.trans hxn).trans (le_self_pow₀ hn1 (by norm_num))
  have w852352 : 2 * Real.log x ^ 3 / Real.log 2 ≤ n := by
    have := w911673 x w579747
    have e : 2 * Real.log x ^ 3 / Real.log 2 = 2 / Real.log 2 * Real.log x ^ 3 := by ring
    rw [e]; linarith
  have w771264 : max CP 0 * Real.log x + 1 ≤ n := by
    have := h7 x w743545; rw [pow_one] at this; linarith
  have w743392 : |B| * Real.log x ≤ n := by
    have := w376869 x w393059; rw [pow_one] at this; linarith
  have w314678 : (cG : ℝ) + cS + 2 ≤ n := by
    have := w004267 x w052336
    simp only [zero_mul, zero_add] at this
    linarith
  have w404670 : 0 < T := lt_of_lt_of_le (pow_pos hx0 _) hT
  have w693574 : (1000 : ℝ) * (⌈A'⌉₊ + ⌈w046811⌉₊ + cG + cS + 20) ≤ w430135 := by exact_mod_cast w645461
  have hA : A' ≤ (⌈A'⌉₊ : ℝ) := Nat.le_ceil A'
  have hAC : w046811 ≤ (⌈w046811⌉₊ : ℝ) := Nat.le_ceil w046811
  have w671926 : (0 : ℝ) ≤ ⌈A'⌉₊ := Nat.cast_nonneg _
  have w736210 : (0 : ℝ) ≤ cG := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  have w757561 : (1000 : ℝ) * (⌈A'⌉₊ + 32) ≤ w430135 := by linarith
  have w807111 : w046811 + 20 ≤ (w430135 : ℝ) * (1 / 1000) := by linarith
  have w254762 : x ≤ T := (le_self_pow₀ hx1 (by omega : w430135 ≠ 0)).trans hT
  have w857782 : 1 ≤ T := by linarith
  have w189132 : Real.log 5 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have w756327 : T ^ (-(3 / 4 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) / 2 := by
    have q : x ^ 1 ≤ T ^ (1 / 4 : ℝ) :=
      w607686.w173978 (k := 1) hx1 hT (r := 1 / 4) (by norm_num) (by push_cast; linarith)
    rw [pow_one] at q
    have e : T ^ (-(1 / 2 : ℝ)) = T ^ (1 / 4 : ℝ) * T ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_add w404670]; norm_num
    rw [e]
    have h0 := Real.rpow_nonneg w404670.le (-(3 / 4 : ℝ))
    have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ T ^ (1 / 4 : ℝ) by linarith) h0
    linarith
  have w643367 : Real.log x ^ 3 ≤ x := by have := h13 x w572813; linarith
  have hx3 : x ^ 3 ≤ T ^ (1 / 2000 : ℝ) :=
    w607686.w173978 (k := 3) hx1 hT (r := 1 / 2000) (by norm_num) (by push_cast; linarith)
  have w486045 : 2 * n * Real.log x ^ 3 ≤ T ^ (1 / 2000 : ℝ) := by
    have w308160 : 0 ≤ Real.log x ^ 3 := pow_nonneg (by linarith) 3
    have a1 : 2 * (n : ℝ) * Real.log x ^ 3 ≤ 2 * x * x := mul_le_mul (by linarith) w643367 w308160 (by linarith)
    have a2 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ x by linarith) (sq_nonneg x)
    linarith
  have hz : x ≤ T ^ (1 / 2000 : ℝ) := by
    have h1 : x ^ 1 ≤ T ^ (1 / 2000 : ℝ) :=
      w607686.w173978 (k := 1) hx1 hT (r := 1 / 2000) (by norm_num) (by push_cast; linarith)
    rwa [pow_one] at h1
  have hyx : x ≤ T ^ (1 / 1000 : ℝ) := by
    have h1 : x ^ 1 ≤ T ^ (1 / 1000 : ℝ) :=
      w607686.w173978 (k := 1) hx1 hT (r := 1 / 1000) (by norm_num) (by push_cast; linarith)
    rwa [pow_one] at h1
  have hyz : T ^ (1 / 2000 : ℝ) * T ^ (1 / 2000 : ℝ) = T ^ (1 / 1000 : ℝ) := by
    rw [← Real.rpow_add w404670]; norm_num
  have w429646 : x ^ 32 ≤ T ^ (1 / 1000 : ℝ) :=
    w607686.w173978 (k := 32) hx1 hT (r := 1 / 1000) (by norm_num) (by push_cast; linarith)
  have w360849 : T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T ^ (1 / 1000 : ℝ) := by
    have h1 := w428469 (T ^ (1 / 1000 : ℝ)) (w388768.trans hyx)
    rw [pow_one, Real.log_rpow w404670] at h1
    linarith
  have w322517 : ((n : ℝ) ^ 4) ^ 3 ≤ x ^ 12 := by
    rw [← pow_mul]; exact pow_le_pow_left₀ w143865 w719159 _
  have w643135 : 18 * x ^ 12 ≤ T ^ (1 / 1000 : ℝ) := by
    have a1 : x ≤ x ^ 20 := le_self_pow₀ hx1 (by norm_num)
    have a2 := mul_le_mul_of_nonneg_left (show (18 : ℝ) ≤ x ^ 20 by linarith) (pow_nonneg hx0.le 12)
    have e : x ^ 12 * x ^ 20 = x ^ 32 := by ring
    linarith
  have w333658 : 0 ≤ T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg w404670.le _
  have w047207 : 2 * T ^ (1 / 2000 : ℝ) + ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) / 3 := by
    have := mul_le_mul_of_nonneg_right (show (36 : ℝ) ≤ T ^ (1 / 2000 : ℝ) by linarith) w333658
    linarith
  have w915526 : 12 * ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) := by linarith
  have w165716 : T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T / 4 := by
    have q : x ^ 1 ≤ T ^ (999 / 1000 : ℝ) :=
      w607686.w173978 (k := 1) hx1 hT (r := 999 / 1000) (by norm_num) (by push_cast; linarith)
    rw [pow_one] at q
    have e : T ^ (1 / 1000 : ℝ) * T ^ (999 / 1000 : ℝ) = T := by
      rw [← Real.rpow_add w404670]; norm_num
    have hy0 : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg w404670.le _
    have := mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ T ^ (999 / 1000 : ℝ) by linarith) hy0
    linarith
  have hxa : 0 ≤ x ^ w046811 := Real.rpow_nonneg hx0.le _
  have w025995 : x ^ w046811 * ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ T ^ (1 / 1000 : ℝ) := by
    have a1 : (n : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ w143865 w719159 4
    have a2 : ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ (2 * x) * (4 * x ^ 4) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have a3 : x ≤ x ^ 10 := le_self_pow₀ hx1 (by norm_num)
    have w560602 := mul_le_mul_of_nonneg_left (show (8 : ℝ) ≤ x ^ 10 by linarith) (pow_nonneg hx0.le 5)
    have w531508 : ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ x ^ 15 := by linarith
    have w117542 : x ^ (15 : ℝ) = x ^ (15 : ℕ) := by exact_mod_cast Real.rpow_natCast x 15
    calc x ^ w046811 * ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) = x ^ w046811 * (((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4)) := by ring
      _ ≤ x ^ w046811 * x ^ 15 := mul_le_mul_of_nonneg_left w531508 hxa
      _ = x ^ (w046811 + 15) := by rw [Real.rpow_add hx0, w117542]
      _ ≤ T ^ (1 / 1000 : ℝ) := w607686.w215739 hx1 hT (by norm_num) (by linarith)
  have w710334 : ((n : ℝ) ^ 4) ^ 3 ≤ x ^ w046811 := by
    have w824796 : x ^ (12 : ℝ) = x ^ (12 : ℕ) := by exact_mod_cast Real.rpow_natCast x 12
    calc ((n : ℝ) ^ 4) ^ 3 ≤ x ^ 12 := w322517
      _ = x ^ (12 : ℝ) := w824796.symm
      _ ≤ x ^ w046811 := Real.rpow_le_rpow_of_exponent_le hx1 w943180
  have hxi : 8 * x⁻¹ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ x by linarith) (inv_nonneg.2 hx0.le)
    rwa [mul_inv_cancel₀ hx0.ne'] at this
  have w370952 : x ^ (-(1 : ℝ)) = x⁻¹ := Real.rpow_neg_one x
  have w774412 : 2 * T ^ (-(3 / 4 : ℝ)) + T⁻¹ ≤ T ^ (-(7 / 10 : ℝ)) := by
    have hw := Real.rpow_nonneg w404670.le (-(7 / 10 : ℝ))
    have e1 : T ^ (-(3 / 4 : ℝ)) = T ^ (-(7 / 10 : ℝ)) * T ^ (-(1 / 20 : ℝ)) := by
      rw [← Real.rpow_add w404670]; norm_num
    have e2 : T⁻¹ = T ^ (-(7 / 10 : ℝ)) * T ^ (-(3 / 10 : ℝ)) := by
      rw [← Real.rpow_add w404670, ← Real.rpow_neg_one T]; norm_num
    have w747348 : T ^ (-(1 / 20 : ℝ)) ≤ x ^ (-(1 : ℝ)) :=
      w607686.w250943 hx1 hT (by norm_num) (by linarith)
    have w583709 : T ^ (-(3 / 10 : ℝ)) ≤ x ^ (-(1 : ℝ)) :=
      w607686.w250943 hx1 hT (by norm_num) (by linarith)
    rw [w370952] at w747348 w583709
    rw [e1, e2]
    have c1 := mul_le_mul_of_nonneg_left w747348 hw
    have c2 := mul_le_mul_of_nonneg_left w583709 hw
    have w915672 := mul_le_mul_of_nonneg_left hxi hw
    linarith
  refine ⟨hx1, w246520, hn1, w719159, w760360, w852352, w771264, w743392, w314678, w404670, w189132, w756327, w486045, w360849, w047207, w915526, w165716, w025995, w710334, w774412, ?_⟩
  intro η hη w872672
  have hP := Real.rpow_nonneg hx0.le (-A')
  have f1 : x ^ (-(A' + 1)) = x ^ (-A') * x⁻¹ := by
    rw [show -(A' + 1) = -A' + -1 by ring, Real.rpow_add hx0, w370952]
  have hR := Real.rpow_nonneg hx0.le (-(A' + 30))
  have f2 : x ^ (24 : ℕ) * x ^ (-(A' + 30)) ≤ x ^ (-(A' + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have g1 : T ^ (-(3 / 4 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have g2 : T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ x ^ (-(A' + 30)) :=
    w607686.w250943 hx1 hT (by positivity) (by norm_num; linarith)
  have w731638 : Real.sqrt η ≤ x ^ (-(A' + 30)) := by
    have s1 : Real.sqrt (x ^ (-h₀)) = x ^ (-h₀ * (1 / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
    calc Real.sqrt η ≤ Real.sqrt (x ^ (-h₀)) := Real.sqrt_le_sqrt w872672
      _ = x ^ (-h₀ * (1 / 2)) := s1
      _ ≤ x ^ (-(A' + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have w664804 : 0 ≤ T ^ (-(3 / 4 : ℝ)) + T ^ (-((1 / 3 : ℝ) ^ 5)) + Real.sqrt η :=
    add_nonneg (add_nonneg (Real.rpow_nonneg w404670.le _) (Real.rpow_nonneg w404670.le _)) (Real.sqrt_nonneg _)
  have w720110 : ((n : ℝ) ^ 4) ^ 6 ≤ x ^ (24 : ℕ) := by
    rw [← pow_mul]; exact pow_le_pow_left₀ w143865 w719159 _
  have w285842 : ((n : ℝ) ^ 4) ^ 6 * (T ^ (-(3 / 4 : ℝ)) + T ^ (-((1 / 3 : ℝ) ^ 5)) + Real.sqrt η) ≤
      x ^ (24 : ℕ) * (3 * x ^ (-(A' + 30))) :=
    mul_le_mul w720110 (by linarith) w664804 (pow_nonneg hx0.le _)
  have w915672 := mul_le_mul_of_nonneg_left hxi hP
  rw [f1] at f2 ⊢
  linarith

end w920300.w665743.w301885
