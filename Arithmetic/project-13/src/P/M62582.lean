import P.M70776

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w178017

theorem w268560 : w415911 := by
  intro A d n S b C J t hN hB
  have w906024 := hB.w144903
  have w632629 : (0:ℝ) ≤ J := by linarith
  have hJ1 : (1:ℝ) ≤ J := by linarith
  have w281186 : (0:ℝ) < J := by linarith
  obtain ⟨_, w147913, _⟩ := hB.w115822
  have w143865 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have w579674 : (20:ℝ) ≤ t := by linarith
  have w038255 : (1:ℝ) ≤ t := by linarith
  have w846707 : (0:ℝ) < t := by linarith
  have w128692 : t ^ 500 ≤ J := by
    have hb := hB.w233750
    calc t ^ 500 ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ w038255 (by omega)
      _ ≤ J := hB.w006057
  set w : ℝ := J ^ (1/24 : ℝ) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos w281186 _
  have hw1 : 1 ≤ w := Real.one_le_rpow hJ1 (by norm_num)
  have w976717 : w ^ 24 = J := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul w632629]; norm_num
  have w596092 : J ^ (1/4 : ℝ) = w ^ 6 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul w632629]; norm_num
  have w511238 : J ^ (-7/8 : ℝ) = (w ^ 21)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul w632629, ← Real.rpow_neg w632629]; norm_num
  have w562518 : J ^ (-1/3 : ℝ) = (w ^ 8)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul w632629, ← Real.rpow_neg w632629]; norm_num
  have w907243 : (S.w392597 : ℝ) ≤ w ^ 6 := by
    rw [hN.w392597, ← w596092]; exact Nat.floor_le (Real.rpow_nonneg w632629 _)
  have w342257 : t ^ 2 ≤ J := le_trans (pow_le_pow_right₀ w038255 (by norm_num)) w128692
  have w275207 : S.w456622 ≤ 5 * J ^ 5 := by
    have w043364 : (S.w392597 : ℝ) ^ 2 ≤ J := by
      calc (S.w392597 : ℝ) ^ 2 ≤ (w ^ 6) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) w907243 2
        _ = w ^ 12 := by ring
        _ ≤ w ^ 24 := pow_le_pow_right₀ hw1 (by norm_num)
        _ = J := w976717
    have hX : S.c₀ * (S.w392597 : ℝ) ^ 2 ≤ J ^ 2 := by
      calc S.c₀ * (S.w392597 : ℝ) ^ 2 ≤ t ^ 2 * (S.w392597 : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hN.c₀ (by positivity)
        _ ≤ J * J := mul_le_mul w342257 w043364 (by positivity) w632629
        _ = J ^ 2 := by ring
    have h4 : 4 * J ^ 2 ≤ J ^ 3 := by nlinarith [sq_nonneg J]
    have w173942 : J ≠ 0 := w281186.ne'
    show 4 * (S.w806956 + S.c₀ * (S.w392597 : ℝ) ^ 2) / S.η ≤ 5 * J ^ 5
    rw [hN.w806956, hN.η, div_le_iff₀ (by positivity)]
    have e : 5 * J ^ 5 * J⁻¹ ^ 2 = 5 * J ^ 3 := by field_simp <;> ring
    rw [e]
    linarith
  have w592256 : S.v159054 ≤ 3 * J ^ (-7/8 : ℝ) := by
    rw [w511238]
    show Real.sqrt (8 * S.w392597 * S.η) ≤ _
    rw [hN.η, ← w976717]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have w281603 : w ≠ 0 := hw0.ne'
    calc 8 * (S.w392597 : ℝ) * ((w ^ 24)⁻¹) ^ 2 ≤ 8 * w ^ 6 * ((w ^ 24)⁻¹) ^ 2 := by gcongr
      _ = 8 / w ^ 42 := by field_simp <;> ring
      _ ≤ 9 / w ^ 42 := by gcongr; norm_num
      _ = (3 * (w ^ 21)⁻¹) ^ 2 := by field_simp <;> ring
  refine ⟨w275207, w592256, ?_⟩
  intro p hp0 hp
  rw [w562518] at hp
  have hwt : 32 * t ^ 14 ≤ w ^ 8 := by
    have w404545 : (20:ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) w579674 4
    have h3 : (32 * t ^ 14) ^ 3 ≤ (w ^ 8) ^ 3 := by
      calc (32 * t ^ 14) ^ 3 = 32768 * t ^ 42 := by ring
        _ ≤ t ^ 4 * t ^ 42 := by gcongr; norm_num at w404545; linarith
        _ = t ^ 46 := by ring
        _ ≤ t ^ 500 := pow_le_pow_right₀ w038255 (by norm_num)
        _ ≤ J := w128692
        _ = w ^ 24 := w976717.symm
        _ = (w ^ 8) ^ 3 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
  have w700946 : 0 < w ^ 8 := by positivity
  have w855265 : (1:ℝ) ≤ t ^ 14 := one_le_pow₀ w038255
  have w889846 : (4:ℝ) ≤ w ^ 8 := by linarith
  set q : ℝ := 2 * (w ^ 8)⁻¹ with hq
  have w480655 : 0 < q := by positivity
  have w626432 : q ≤ 2⁻¹ := by
    calc q = 2 * (w ^ 8)⁻¹ := hq
      _ ≤ 2 * (4:ℝ)⁻¹ := by gcongr
      _ = 2⁻¹ := by norm_num
  have w094685 : 1 - q > 0 := by linarith
  have hHp : Real.binEntropy p ≤ Real.binEntropy q :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, le_trans hp w626432⟩ ⟨w480655.le, w626432⟩ hp
  have w285364 : Real.binEntropy q ≤ q * t + q := by
    unfold Real.binEntropy
    have hA : Real.log q⁻¹ ≤ t := by
      have w781514 : q⁻¹ ≤ J := by
        rw [hq, mul_inv, inv_inv, ← w976717]
        have : w ^ 8 ≤ w ^ 24 := pow_le_pow_right₀ hw1 (by norm_num)
        linarith
      calc Real.log q⁻¹ ≤ Real.log J := Real.log_le_log (inv_pos.mpr w480655) w781514
        _ ≤ t := hB.w115411
    have hB' : (1 - q) * Real.log (1 - q)⁻¹ ≤ q := by
      have h1 := Real.one_sub_inv_le_log_of_pos w094685
      have h2 : (1 - q) * (1 - (1 - q)⁻¹) ≤ (1 - q) * Real.log (1 - q) :=
        mul_le_mul_of_nonneg_left h1 w094685.le
      have h3 : (1 - q) * (1 - (1 - q)⁻¹) = -q := by
        rw [mul_sub, mul_inv_cancel₀ w094685.ne']; ring
      rw [Real.log_inv]
      linarith
    have hA' : q * Real.log q⁻¹ ≤ q * t := mul_le_mul_of_nonneg_left hA w480655.le
    linarith
  have hX : Real.binEntropy p + p * (n * S.w794754) ≤ 2 * t ^ 2 * (w ^ 8)⁻¹ := by
    rw [hN.w794754]
    have hpn : p * (n * (11 * t)) ≤ q * (n * (11 * t)) :=
        mul_le_mul_of_nonneg_right hp (by positivity)
    have w654578 : t * (11 * (n : ℝ) + 20) ≤ t * t := mul_le_mul_of_nonneg_left w147913 w846707.le
    have w036682 : t + 1 + n * (11 * t) ≤ t ^ 2 := by nlinarith
    have hk : q * (t + 1 + n * (11 * t)) ≤ q * t ^ 2 := mul_le_mul_of_nonneg_left w036682 w480655.le
    have w423175 : 2 * t ^ 2 * (w ^ 8)⁻¹ = q * t ^ 2 := by rw [hq]; ring
    rw [w423175]
    nlinarith
  have hsq : Real.sqrt (Real.binEntropy p + p * (n * S.w794754)) ≤ 1 / (4 * t ^ 6) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have e1 : 2 * t ^ 2 * (w ^ 8)⁻¹ = (2 * t ^ 2) / w ^ 8 := by ring
    have e2 : (1 / (4 * t ^ 6)) ^ 2 = 1 / (16 * t ^ 12) := by ring
    calc _ ≤ 2 * t ^ 2 * (w ^ 8)⁻¹ := hX
      _ ≤ (1 / (4 * t ^ 6)) ^ 2 := by
        rw [e1, e2, div_le_div_iff₀ w700946 (by positivity)]
        calc 2 * t ^ 2 * (16 * t ^ 12) = 32 * t ^ 14 := by ring
          _ ≤ w ^ 8 := hwt
          _ = 1 * w ^ 8 := by ring
  show 4 * (S.lam : ℝ) * Real.sqrt (Real.binEntropy p + p * (n * S.w794754)) ≤ S.lam / t ^ 6
  have w605702 : (0:ℝ) ≤ S.lam := S.lam.2
  calc 4 * (S.lam : ℝ) * Real.sqrt (Real.binEntropy p + p * (n * S.w794754))
      ≤ 4 * S.lam * (1 / (4 * t ^ 6)) := by gcongr
    _ = S.lam / t ^ 6 := by ring

end w439130.E.w178017
