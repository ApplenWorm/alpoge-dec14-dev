module
public import Mathlib

@[expose] public section

noncomputable section
namespace w883580.Field.v690086.w290103

theorem w782951 {d c S z Q : ℝ} (w579870 : 0 ≤ d) (hd : d ≤ c) (hc : 100 ≤ c) (w234599 : c ^ 10 ≤ S)
    (w307765 : 0 ≤ Real.log Q) (hQ : Real.log Q ≤ 7 * z) (w055033 : z ≤ Real.sqrt S) :
    d * Real.log Q ≤ S / 2 := by
  have hc0 : 0 ≤ c := by linarith
  have hS0 : 0 ≤ S := le_trans (by positivity) w234599
  have h1 : Real.sqrt ((c ^ 5) ^ 2) ≤ Real.sqrt S :=
    Real.sqrt_le_sqrt (by rw [← pow_mul]; exact w234599)
  rw [Real.sqrt_sq (by positivity)] at h1
  have h4 : (10 : ℝ) ^ 8 ≤ c ^ 4 := by
    calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
      _ ≤ c ^ 4 := pow_le_pow_left₀ (by norm_num) hc 4
  have w428469 : 14 * c ≤ c ^ 5 := by
    have : c ^ 5 = c * c ^ 4 := by ring
    rw [this]; nlinarith
  have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0
  have hs0 : 0 ≤ Real.sqrt S := Real.sqrt_nonneg S
  have w333658 : 0 ≤ 7 * z := w307765.trans hQ
  calc d * Real.log Q ≤ c * (7 * z) := mul_le_mul hd hQ w307765 hc0
    _ ≤ c * (7 * Real.sqrt S) := by gcongr
    _ = (14 * c) * Real.sqrt S / 2 := by ring
    _ ≤ c ^ 5 * Real.sqrt S / 2 := by gcongr
    _ ≤ Real.sqrt S * Real.sqrt S / 2 := by gcongr
    _ = S / 2 := by rw [hsq]

theorem v050269 {S G w046264 z lam Y Q N d c : ℝ} (hN : 1 ≤ N) (hS : 100 ≤ S) (hG : 1 ≤ G) (hL2 : 2 ≤ w046264)
    (w147088 : Real.log S ≤ w046264) (w406982 : Real.log G ≤ w046264) (w396579 : Real.log Y ≤ w046264) (hY : 1 ≤ Y) (w922698 : 1 ≤ z)
    (w055033 : z ≤ Real.sqrt S) (hQ : 1 ≤ Q) (hQz : Real.log Q ≤ 7 * z) (w605702 : S ^ 40 ≤ lam) (w579870 : 0 ≤ d)
    (hd : d ≤ c) (hc1 : 1 ≤ c) (w916902 : c ≤ w046264) :
    N * ((S ^ 30 + 4 * c * lam * (40 * Real.sqrt (2 * d * Real.log Q + 2) *
        (1 + Real.log (Real.sqrt (2 * d * Real.log Q + 2) * G ^ 2)) + 4) ^ 2 * Real.log (2 * Y ^ 2)) + S ^ 30) +
      S ^ 30 + 2 * S ^ 30 ≤ 10 ^ 7 * N * lam * z * w046264 ^ 5 := by
  set σ := Real.sqrt (2 * d * Real.log Q + 2) with hσ
  have w497336 : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have w704042 : 0 ≤ d * Real.log Q := mul_nonneg w579870 w497336
  have hσ2 : σ ^ 2 = 2 * d * Real.log Q + 2 := Real.sq_sqrt (by nlinarith)
  have hσ1 : 1 ≤ σ := by
    rw [hσ, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have w732630 : 0 < σ := by linarith
  have hc0 : 0 < c := by linarith
  have hS0 : 0 < S := by linarith
  have w333658 : 0 < z := by linarith
  have w049608 : d * Real.log Q ≤ c * (7 * z) := mul_le_mul hd hQz w497336 hc0.le
  have w401600 : σ ^ 2 ≤ 16 * c * z := by
    rw [hσ2]
    have : 2 ≤ 2 * c * z := by nlinarith
    nlinarith
  have w205120 : Real.log z ≤ w046264 / 2 := by
    have h1 : Real.log z ≤ Real.log (Real.sqrt S) := Real.log_le_log w333658 w055033
    rw [Real.log_sqrt hS0.le] at h1
    linarith
  have w846386 : Real.log c ≤ w046264 := (Real.log_le_sub_one_of_pos hc0).trans (by linarith)
  have w650891 : Real.log σ ≤ 2 * w046264 := by
    have h1 : Real.log σ = Real.log (σ ^ 2) / 2 := by rw [Real.log_pow]; push_cast; ring
    have h2 : Real.log (σ ^ 2) ≤ Real.log (16 * c * z) := Real.log_le_log (by positivity) w401600
    have h3 : Real.log (16 * c * z) = Real.log 16 + Real.log c + Real.log z := by
      rw [Real.log_mul (by positivity) w333658.ne', Real.log_mul (by norm_num) hc0.ne']
    have h4 : Real.log 16 < 3 := by
      have : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
      rw [this]; linarith [Real.log_two_lt_d9]
    rw [h1]; linarith
  have w203203 : 0 ≤ Real.log σ := Real.log_nonneg hσ1
  have w870257 : 0 ≤ Real.log G := Real.log_nonneg hG
  have hA : Real.log (σ * G ^ 2) = Real.log σ + 2 * Real.log G := by
    rw [Real.log_mul w732630.ne' (by positivity), Real.log_pow]; push_cast; ring
  set A := 1 + Real.log (σ * G ^ 2) with w948971
  have w671926 : 0 ≤ A := by rw [w948971, hA]; linarith
  have w133273 : A ≤ 5 * w046264 := by rw [w948971, hA]; linarith
  set ρ := 40 * σ * A + 4 with hρ
  have w401770 : 0 ≤ ρ := by positivity
  have w519287 : 2 ≤ σ * w046264 := by
    have := mul_le_mul hσ1 hL2 (by norm_num) w732630.le
    linarith
  have w123418 : ρ ≤ 202 * σ * w046264 := by
    have : σ * A ≤ σ * (5 * w046264) := mul_le_mul_of_nonneg_left w133273 w732630.le
    rw [hρ]; linarith
  have w337119 : ρ ^ 2 ≤ 652864 * c * z * w046264 ^ 2 := by
    have h1 : ρ ^ 2 ≤ (202 * σ * w046264) ^ 2 := pow_le_pow_left₀ w401770 w123418 2
    have h2 : (202 * σ * w046264) ^ 2 = 40804 * σ ^ 2 * w046264 ^ 2 := by ring
    have h3 : 40804 * σ ^ 2 * w046264 ^ 2 ≤ 40804 * (16 * c * z) * w046264 ^ 2 := by
      have := sq_nonneg w046264
      gcongr
    linarith
  have w594193 : Real.log (2 * Y ^ 2) ≤ 3 * w046264 := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    push_cast; linarith
  have w673450 : 0 ≤ Real.log (2 * Y ^ 2) := Real.log_nonneg (by nlinarith)
  have w740422 : 0 ≤ lam := le_trans (by positivity) w605702
  have hcc : c * c ≤ w046264 ^ 2 := by nlinarith
  have hT : 4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2) ≤ 7834368 * (lam * z * w046264 ^ 5) := by
    have h1 : lam * ρ ^ 2 ≤ lam * (652864 * c * z * w046264 ^ 2) := mul_le_mul_of_nonneg_left w337119 w740422
    have h2 : lam * ρ ^ 2 * Real.log (2 * Y ^ 2) ≤ lam * (652864 * c * z * w046264 ^ 2) * (3 * w046264) :=
      mul_le_mul h1 w594193 w673450 (by positivity)
    have h3 : 4 * c * (lam * (652864 * c * z * w046264 ^ 2) * (3 * w046264)) =
        7834368 * (c * c) * (lam * z * w046264 ^ 3) := by ring
    have h4 : 7834368 * (c * c) * (lam * z * w046264 ^ 3) ≤ 7834368 * w046264 ^ 2 * (lam * z * w046264 ^ 3) := by
      have : 0 ≤ lam * z * w046264 ^ 3 := by positivity
      gcongr
    have h5 : 4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2) = 4 * c * (lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) := by ring
    have w911673 : 4 * c * (lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) ≤
        4 * c * (lam * (652864 * c * z * w046264 ^ 2) * (3 * w046264)) := by gcongr
    have h7 : 7834368 * w046264 ^ 2 * (lam * z * w046264 ^ 3) = 7834368 * (lam * z * w046264 ^ 5) := by ring
    linarith
  have w595136 : 0 ≤ N := by linarith
  have w938736 : S ^ 30 ≤ lam := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) w605702
  have w327293 : 32 ≤ w046264 ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL2 5
    norm_num at this; linarith
  have w811480 : 32 ≤ z * w046264 ^ 5 := by
    have := mul_le_mul w922698 w327293 (by norm_num) w333658.le
    linarith
  have w376869 : 8 * lam ≤ lam * z * w046264 ^ 5 := by
    have h1 := mul_le_mul_of_nonneg_left w811480 w740422
    have h2 : lam * (z * w046264 ^ 5) = lam * z * w046264 ^ 5 := by ring
    linarith
  have w690640 := mul_le_mul_of_nonneg_left hT w595136
  have w790653 := mul_le_mul_of_nonneg_left w938736 w595136
  have w393059 := mul_le_mul_of_nonneg_left w376869 w595136
  have w578794 : S ^ 30 ≤ N * S ^ 30 := le_mul_of_one_le_left (by positivity) hN
  have hE : N * ((S ^ 30 + 4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) + S ^ 30) + S ^ 30 + 2 * S ^ 30 =
      2 * (N * S ^ 30) + N * (4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) + 3 * S ^ 30 := by ring
  have hR : 10 ^ 7 * N * lam * z * w046264 ^ 5 = 10000000 * (N * (lam * z * w046264 ^ 5)) := by ring
  have w043364 : N * (7834368 * (lam * z * w046264 ^ 5)) = 7834368 * (N * (lam * z * w046264 ^ 5)) := by ring
  have w870891 : N * (8 * lam) = 8 * (N * lam) := by ring
  rw [hE, hR]
  rw [w043364] at w690640
  rw [w870891] at w393059
  have hX : 0 ≤ N * (lam * z * w046264 ^ 5) := by positivity
  linarith

end w883580.Field.v690086.w290103
