module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace w920300.w593375.w917972

theorem w849280 (c₂ : ℕ) {S z k N T β t : ℝ} (hS : 100 ≤ S) (w333658 : 0 ≤ z) (w055033 : z ≤ S) (w578897 : 1 ≤ k)
    (w302204 : k ≤ S) (hN : S ^ 20 ≤ N) (w690640 : N ^ 10 ≤ T) (hT : S ^ 30 ≤ T) (hβ : T ^ 30 ≤ β) (w846707 : 0 ≤ t)
    (ht : t ≤ 2 * z * β) :
    N * (k * (β / (2 * T))) + N * ((S ^ 7)⁻¹ * (10 * t * √(k * z))) +
        (√N * (√(k * (z + 1)) + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹) * (10 * t * √(k * z)) +
        (√N * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹) * (t * √(k * N * z)) ≤ k * N * β / S ^ 4 ∧
      N * (β * S ^ c₂) + N * 2000 * (N * (S ^ c₂ + 2)) *
          Real.log (2 * (N * (S ^ c₂ + 2)) / (N ^ 2 * S ^ 10)⁻¹) ≤
        2 * (k * N) * β * S ^ (2 * c₂ + 13) := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have w901280 : S ≠ 0 := hS0.ne'
  have w264161 : S ≤ S ^ 20 := le_self_pow₀ hS1 (by norm_num)
  have w595136 : 0 < N := by linarith
  have w052339 : N ≠ 0 := w595136.ne'
  have w609774 : 100 ≤ N := by linarith
  have w857782 : 1 ≤ T := by linarith [one_le_pow₀ (n := 30) hS1]
  have w404670 : 0 < T := by linarith
  have w414016 : T ≤ T ^ 30 := le_self_pow₀ w857782 (by norm_num)
  have w814361 : 0 < β := by linarith
  have w621846 : N ^ 10 ≤ β := by linarith
  have w194148 : 16 ≤ S ^ 10 := by linarith [le_self_pow₀ (n := 10) hS1 (by norm_num)]
  refine ⟨?_, ?_⟩
  · have w117194 : √(k * N * z) = √N * √(k * z) := by
      rw [show k * N * z = N * (k * z) by ring, Real.sqrt_mul w595136.le]
    rw [w117194]
    have w633166 : S ^ 10 ≤ √N := by
      have h := Real.sqrt_le_sqrt (show (S ^ 10) ^ 2 ≤ N by rw [← pow_mul]; exact hN)
      rwa [Real.sqrt_sq (by positivity)] at h
    have w661428 : √N ^ 2 = N := Real.sq_sqrt w595136.le
    have w598055 : √(k * z) ≤ S := by
      have h := Real.sqrt_le_sqrt (show k * z ≤ S * S from mul_le_mul w302204 w055033 w333658 hS0.le)
      rwa [Real.sqrt_mul_self hS0.le] at h
    have w124902 : √(k * (z + 1)) ≤ 2 * S := by
      have h := Real.sqrt_le_sqrt (show k * (z + 1) ≤ (2 * S) ^ 2 by
        have h1 := mul_le_mul w302204 (show z + 1 ≤ S + 1 by linarith) (by linarith) hS0.le
        have h2 := mul_le_mul_of_nonneg_left hS1 hS0.le
        linarith)
      rwa [Real.sqrt_sq (by positivity)] at h
    set w114542 := √N with hsN
    set sk := √(k * z) with hsk
    set w886273 := √(k * (z + 1)) with w154753
    have w959327 : 0 ≤ sk := Real.sqrt_nonneg _
    have w479922 : 0 ≤ w886273 := Real.sqrt_nonneg _
    have w515400 : 1 ≤ w114542 := le_trans (one_le_pow₀ hS1) w633166
    have htS : t ≤ 2 * S * β := by
      have := mul_le_mul_of_nonneg_right w055033 w814361.le
      linarith
    have w008677 : t * sk ≤ 2 * S ^ 2 * β := by
      have := mul_le_mul htS w598055 w959327 (by positivity)
      linarith
    have w401770 : 0 ≤ 10 * t * sk := by positivity
    have hρ : 10 * t * sk ≤ 20 * S ^ 2 * β := by linarith
    set X := k * N * β / (5 * S ^ 4) with hX
    have w966046 : 0 ≤ X := by positivity
    have w507664 : (S ^ 7)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
    have w175039 : 0 ≤ (S ^ 7)⁻¹ := by positivity
    have w036682 : ∀ c : ℝ, c ≤ 20 → c * N * β / S ^ 5 ≤ X := by
      intro c hc
      rw [hX, div_le_div_iff₀ (by positivity) (by positivity)]
      have w715732 : 100 ≤ k * S := by
        have := mul_le_mul_of_nonneg_right w578897 hS0.le
        linarith
      have w205049 : 0 ≤ N * β * S ^ 4 := by positivity
      have ha := mul_le_mul_of_nonneg_left w715732 w205049
      have hb := mul_le_mul_of_nonneg_left hc w205049
      have e : N * β * S ^ 4 * (k * S) = k * N * β * S ^ 5 := by ring
      linarith
    have h1 : N * (k * (β / (2 * T))) ≤ X := by
      rw [show N * (k * (β / (2 * T))) = k * N * β / (2 * T) by ring]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have w492433 : 100 ≤ S ^ 26 := by linarith [le_self_pow₀ (n := 26) hS1 (by norm_num)]
      have w687945 : S ^ 30 = S ^ 4 * S ^ 26 := by ring
      have := mul_le_mul_of_nonneg_left w492433 (by positivity : (0 : ℝ) ≤ S ^ 4)
      linarith
    have h2 : N * ((S ^ 7)⁻¹ * (10 * t * sk)) ≤ X := by
      calc N * ((S ^ 7)⁻¹ * (10 * t * sk)) ≤ N * ((S ^ 7)⁻¹ * (20 * S ^ 2 * β)) := by gcongr
        _ = 20 * N * β / S ^ 5 := by field_simp; try ring
        _ ≤ X := w036682 20 (by norm_num)
    have h3 : (w114542 * (w886273 + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹) * (10 * t * sk) ≤ X := by
      have w306891 : 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹ ≤ 1 := by
        rw [show 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹ = 16 / S ^ 10 by field_simp,
          div_le_one (by positivity)]
        exact w194148
      have hc : w114542 * (w886273 + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹ ≤ 4 * S * w114542 := by
        have ha : w114542 * (w886273 + (S ^ 7)⁻¹) ≤ w114542 * (2 * S + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have w175645 : w114542 ≤ S * w114542 := le_mul_of_one_le_left (by linarith) hS1
        linarith
      have w347544 : 400 * S ^ 7 ≤ k * w114542 := by
        have w578794 : 400 ≤ S ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num) hS 3
          norm_num at this
          linarith
        have e : S ^ 10 = S ^ 3 * S ^ 7 := by ring
        have h1 := mul_le_mul_of_nonneg_right w578794 (by positivity : (0 : ℝ) ≤ S ^ 7)
        have h2 := mul_le_mul_of_nonneg_right w578897 (by linarith : (0 : ℝ) ≤ w114542)
        linarith
      calc (w114542 * (w886273 + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹) * (10 * t * sk)
          ≤ (4 * S * w114542) * (20 * S ^ 2 * β) := mul_le_mul hc hρ w401770 (by positivity)
        _ ≤ X := by
          rw [hX, le_div_iff₀ (by positivity), ← w661428]
          have hb : 0 ≤ w114542 * β := by positivity
          have := mul_le_mul_of_nonneg_right w347544 hb
          linarith
    have h4 : (w114542 * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹) * (t * (w114542 * sk)) ≤ X := by
      have hA : 1 ≤ w114542 * (S ^ 7)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        have : S ^ 7 ≤ S ^ 10 := pow_le_pow_right₀ hS1 (by norm_num)
        linarith
      have hB : 4 * N * (N ^ 2 * S ^ 10)⁻¹ ≤ 1 := by
        rw [show 4 * N * (N ^ 2 * S ^ 10)⁻¹ = 4 / (N * S ^ 10) by field_simp; try ring,
          div_le_one (by positivity)]
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ N by linarith)
          (by positivity : (0 : ℝ) ≤ S ^ 10)
        linarith
      have hc : w114542 * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹ ≤ 2 * (w114542 * (S ^ 7)⁻¹) := by linarith
      have hd : t * (w114542 * sk) ≤ w114542 * (2 * S ^ 2 * β) := by
        rw [show t * (w114542 * sk) = w114542 * (t * sk) by ring]
        exact mul_le_mul_of_nonneg_left w008677 (by linarith)
      calc (w114542 * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹) * (t * (w114542 * sk))
          ≤ (2 * (w114542 * (S ^ 7)⁻¹)) * (w114542 * (2 * S ^ 2 * β)) :=
            mul_le_mul hc hd (by positivity) (by positivity)
        _ = 4 * N * β / S ^ 5 := by rw [← w661428]; field_simp; try ring
        _ ≤ X := w036682 4 (by norm_num)
    have w574061 : k * N * β / S ^ 4 = 5 * X := by rw [hX]; field_simp; try ring
    rw [w574061]
    linarith
  · set y := S ^ c₂ with hy
    have hy1 : 1 ≤ y := one_le_pow₀ hS1
    have w462571 : S ^ (2 * c₂ + 13) = y ^ 2 * S ^ 13 := by rw [hy]; ring
    have hx : 2 * (N * (y + 2)) / (N ^ 2 * S ^ 10)⁻¹ = 2 * N ^ 3 * (y + 2) * S ^ 10 := by
      rw [div_inv_eq_mul]; ring
    rw [hx, w462571]
    have w463900 : Real.log (2 * N ^ 3 * (y + 2) * S ^ 10) ≤ 2 * N ^ 3 * (y + 2) * S ^ 10 := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * N ^ 3 * (y + 2) * S ^ 10)
      linarith
    have w360284 : 36000 ≤ N ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) w609774 3
      norm_num at this
      linarith
    have w743545 : N ^ 7 ≤ N ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have w960517 : 36000 * N ^ 4 ≤ β := by
      have : 36000 * N ^ 4 ≤ N ^ 3 * N ^ 4 :=
        mul_le_mul_of_nonneg_right w360284 (by positivity)
      have e : N ^ 3 * N ^ 4 = N ^ 7 := by ring
      linarith
    have hyy' : y ≤ y ^ 2 := by
      have := mul_le_mul_of_nonneg_left hy1 (by linarith : (0 : ℝ) ≤ y)
      nlinarith
    have w315725 : (y + 2) ^ 2 ≤ 9 * y ^ 2 := by nlinarith
    have w575649 : 1 ≤ S ^ 13 := one_le_pow₀ hS1
    have w215903 : y ≤ k * (y ^ 2 * S ^ 13) := by
      have b : y ^ 2 ≤ y ^ 2 * S ^ 13 := le_mul_of_one_le_right (by positivity) w575649
      have c : y ^ 2 * S ^ 13 ≤ k * (y ^ 2 * S ^ 13) := le_mul_of_one_le_left (by positivity) w578897
      linarith [hyy']
    have w053627 : y ^ 2 * S ^ 10 ≤ k * (y ^ 2 * S ^ 13) := by
      have b : y ^ 2 * S ^ 10 ≤ y ^ 2 * S ^ 13 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) (by positivity)
      have c : y ^ 2 * S ^ 13 ≤ k * (y ^ 2 * S ^ 13) := le_mul_of_one_le_left (by positivity) w578897
      linarith
    have w205049 : 0 ≤ N * β := by positivity
    calc N * (β * y) + N * 2000 * (N * (y + 2)) * Real.log (2 * N ^ 3 * (y + 2) * S ^ 10)
        ≤ N * (β * y) + N * 2000 * (N * (y + 2)) * (2 * N ^ 3 * (y + 2) * S ^ 10) := by
          gcongr
      _ = N * β * y + 4000 * N ^ 5 * (y + 2) ^ 2 * S ^ 10 := by ring
      _ ≤ N * β * y + 36000 * N ^ 4 * (N * y ^ 2 * S ^ 10) := by
          have := mul_le_mul_of_nonneg_left w315725 (by positivity : (0 : ℝ) ≤ 4000 * N ^ 5 * S ^ 10)
          linarith
      _ ≤ N * β * y + β * (N * y ^ 2 * S ^ 10) := by gcongr
      _ ≤ 2 * (k * N) * β * (y ^ 2 * S ^ 13) := by
          have h1 := mul_le_mul_of_nonneg_left w215903 w205049
          have h2 := mul_le_mul_of_nonneg_left w053627 w205049
          linarith

end w920300.w593375.w917972
