import P.M32193

open scoped NNReal
noncomputable section
namespace w403962
open w357961 w357961.w075803 w357961.w075803.w700974 w903466

private lemma w028649 {q : ℝ} (w094685 : q < 1) :
    Real.binEntropy q ≤ q * (Real.log q⁻¹ + 1) := by
  have w651868 : 0 < 1 - q := sub_pos.2 w094685
  have h : (1 - q) * Real.log (1 - q)⁻¹ ≤ q :=
    calc (1 - q) * Real.log (1 - q)⁻¹ ≤ (1 - q) * ((1 - q)⁻¹ - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 w651868)) w651868.le
      _ = q := by rw [mul_sub, mul_inv_cancel₀ w651868.ne']; ring
  rw [Real.binEntropy]
  linarith

def w582463 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n)
  (b C : ℕ) (J t : ℝ), w222001 S b J t → w799988 n b C S.w888671 J t →
  S.w068945 ≤ 5 * J ^ 5 ∧ S.w675907 ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.w565653 p ≤ S.lam / t ^ 6

theorem w954317 : w582463 := by
  intro A d n S b C J t hS hL
  have w513829 : (20 : ℝ) ≤ J := hL.w310904
  have w632629 : (0 : ℝ) ≤ J := by linarith
  have ht : (20 : ℝ) ≤ t := by linarith [hL.w959163.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have w038255 : (1 : ℝ) ≤ t := by linarith
  have w418505 : t ^ 500 ≤ J := by
    have hb := hL.w376248
    exact (pow_le_pow_right₀ w038255 (by omega)).trans hL.w845750
  have w342257 : t ^ 2 ≤ J := (pow_le_pow_right₀ w038255 (by norm_num)).trans w418505
  set w : ℝ := J ^ (1 / 24 : ℝ) with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have w976717 : w ^ 24 = J := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul w632629]; norm_num
  have w493113 : J ^ (1 / 4 : ℝ) = w ^ 6 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul w632629]; norm_num
  have w225075 : J ^ (-7 / 8 : ℝ) = (w ^ 21)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul w632629, ← Real.rpow_neg w632629]; norm_num
  have w011952 : J ^ (-1 / 3 : ℝ) = (w ^ 8)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul w632629, ← Real.rpow_neg w632629]; norm_num
  have hR : (S.w128037 : ℝ) ≤ w ^ 6 := by
    rw [hS.w128037, ← w493113]; exact Nat.floor_le (by positivity)
  refine ⟨?_, ?_, ?_⟩
  ·
    have w043364 : (S.w128037 : ℝ) ^ 2 ≤ J :=
      calc (S.w128037 : ℝ) ^ 2 ≤ (w ^ 6) ^ 2 := by gcongr
        _ ≤ w ^ 24 := by rw [← pow_mul]; exact pow_le_pow_right₀ hw1 (by norm_num)
        _ = J := w976717
    have hc : S.w888671 * (S.w128037 : ℝ) ^ 2 ≤ J ^ 2 :=
      calc S.w888671 * (S.w128037 : ℝ) ^ 2 ≤ t ^ 2 * (S.w128037 : ℝ) ^ 2 := by
            gcongr; exact hS.w888671
        _ ≤ J * J := by gcongr
        _ = J ^ 2 := by ring
    rw [w361980.w068945, hS.w710886, hS.η, inv_pow, div_inv_eq_mul]
    calc 4 * (J ^ 3 + S.w888671 * (S.w128037 : ℝ) ^ 2) * J ^ 2
        ≤ 4 * (J ^ 3 + J ^ 2) * J ^ 2 := by gcongr
      _ ≤ 5 * J ^ 5 := by linarith [mul_nonneg (pow_nonneg w632629 4) (by linarith : (0 : ℝ) ≤ J - 4)]
  ·
    rw [w361980.w675907, hS.η, w225075, ← w976717]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc 8 * (S.w128037 : ℝ) * ((w ^ 24)⁻¹) ^ 2 ≤ 9 * w ^ 6 * ((w ^ 24)⁻¹) ^ 2 := by
          gcongr; norm_num
      _ = (3 * (w ^ 21)⁻¹) ^ 2 := by field_simp; ring
  ·
    intro p hp0 hp
    rw [w011952] at hp
    have hwt : 32 * t ^ 14 ≤ w ^ 8 := by
      have h3 : (32 * t ^ 14) ^ 3 ≤ (w ^ 8) ^ 3 :=
        calc (32 * t ^ 14) ^ 3 = 32768 * t ^ 42 := by ring
          _ ≤ t ^ 4 * t ^ 42 := by
            gcongr
            exact (by norm_num : (32768 : ℝ) ≤ 20 ^ 4).trans (pow_le_pow_left₀ (by norm_num) ht 4)
          _ = t ^ 46 := by ring
          _ ≤ J := (pow_le_pow_right₀ w038255 (by norm_num)).trans w418505
          _ = (w ^ 8) ^ 3 := by rw [← w976717]; ring
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
    have w562518 : (32 : ℝ) ≤ w ^ 8 := by linarith [one_le_pow₀ (n := 14) w038255]
    set q : ℝ := 2 * (w ^ 8)⁻¹ with hq
    have w190203 : 0 < q := by positivity
    have w423175 : q ≤ 2⁻¹ :=
      calc q ≤ 2 * (4 : ℝ)⁻¹ := by rw [hq]; gcongr; linarith
        _ = 2⁻¹ := by norm_num
    have w768266 : q⁻¹ ≤ J := by
      rw [hq, mul_inv, inv_inv, ← w976717]
      linarith [pow_le_pow_right₀ hw1 (show 8 ≤ 24 by norm_num)]
    have hH : Real.binEntropy p ≤ q * (t + 1) :=
      calc Real.binEntropy p ≤ Real.binEntropy q :=
            Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, hp.trans w423175⟩ ⟨w190203.le, w423175⟩ hp
        _ ≤ q * (Real.log q⁻¹ + 1) := w028649 (by linarith)
        _ ≤ q * (t + 1) := by
            gcongr; exact (Real.log_le_log (by positivity) w768266).trans hL.w115411
    have hsum : Real.binEntropy p + p * (n * S.w768481) ≤ (1 / (4 * t ^ 6)) ^ 2 := by
      rw [hS.w768481]
      have hpn : p * (n * (11 * t)) ≤ q * (n * (11 * t)) := by gcongr
      have w147913 : t + 1 + n * (11 * t) ≤ t ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hL.w959163.2.1 (by linarith : (0 : ℝ) ≤ t)]
      have hqt : q * t ^ 2 ≤ (1 / (4 * t ^ 6)) ^ 2 := by
        rw [hq, show (1 / (4 * t ^ 6)) ^ 2 = 1 / (16 * t ^ 12) by ring,
          le_div_iff₀ (by positivity)]
        calc 2 * (w ^ 8)⁻¹ * t ^ 2 * (16 * t ^ 12) = 32 * t ^ 14 / w ^ 8 := by ring
          _ ≤ 1 := (div_le_one (by positivity)).2 hwt
      linarith [mul_le_mul_of_nonneg_left w147913 w190203.le]
    rw [w361980.w565653]
    calc 4 * (S.lam : ℝ) * √(Real.binEntropy p + p * (n * S.w768481))
        ≤ 4 * S.lam * (1 / (4 * t ^ 6)) := by
          gcongr; exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩
      _ = S.lam / t ^ 6 := by field_simp

end w403962
