module
public import P.M23598
public import P.M03037
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section
namespace w883580.Field.v690086
namespace w427735

theorem w896078 {S G L l B Q Λ k R d w809109 : ℝ} (hS : 100 ≤ S) (w903318 : S ^ 50 ≤ G) (hΛ : G ^ 1000 ≤ Λ)
    (w147088 : L ^ 40 ≤ S) (hL : 2 ≤ L) (w578897 : 1 ≤ k) (w394241 : k ≤ L ^ 2) (hR1 : 1 ≤ R)
    (hR : R ≤ 100 * l * L ^ 2 + 4) (w239942 : 1 ≤ l) (w726199 : l ^ 2 ≤ G) (hB : B ≤ l * S) (hQ : 1 ≤ Q)
    (w119461 : Real.log Q ≤ S ^ (1 / 4 : ℝ)) (w579870 : 0 ≤ d) (hdc : d ≤ w809109) (w384665 : w809109 ^ 10 ≤ S) :
    (k + 1) * (d * (4 * (k * R + 1) * (w809109 / 1000 * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) / Λ) ≤ (S ^ 9)⁻¹ := by
  have hS1 : 1 ≤ S := by linarith
  have w315607 : S ≤ G := (le_self_pow₀ hS1 (by norm_num)).trans w903318
  have w005050 : 100 ≤ G := by linarith
  have w417284 : 1 ≤ G := by linarith
  have w736210 : 0 ≤ G := by linarith
  have w831488 : 1 ≤ L := by linarith
  have w406982 : L ≤ G := ((le_self_pow₀ w831488 (by norm_num)).trans w147088).trans w315607
  have w895857 : l ≤ G := (le_self_pow₀ w239942 (by norm_num)).trans w726199
  have w532320 : 0 ≤ k := by linarith
  have w221876 : 0 ≤ R := by linarith
  have w308160 : 0 ≤ l := by linarith
  have w688451 : G ^ 2 = G * G := by ring
  have w009056 : k ≤ G ^ 2 := w394241.trans (pow_le_pow_left₀ (by linarith) w406982 2)
  have w717807 : l * L ^ 2 ≤ G ^ 3 := by
    have h1 : L ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (by linarith) w406982 2
    calc l * L ^ 2 ≤ G * G ^ 2 := mul_le_mul w895857 h1 (by positivity) w736210
      _ = G ^ 3 := by ring
  have w626430 : 1 ≤ G ^ 3 := one_le_pow₀ w417284
  have w018527 : 10000 ≤ G ^ 2 := by
    have h := mul_le_mul w005050 w005050 (by norm_num) w736210
    linarith
  have w889387 : R ≤ G ^ 5 := by
    have h := mul_le_mul_of_nonneg_right w018527 (by positivity : (0 : ℝ) ≤ G ^ 3)
    have h5 : G ^ 5 = G ^ 2 * G ^ 3 := by ring
    rw [h5]; linarith
  have hK1 : 1 ≤ k * R + 1 := by have := mul_nonneg w532320 w221876; linarith
  have hK0 : 0 ≤ k * R + 1 := by linarith
  have hKG : k * R + 1 ≤ G ^ 8 := by
    have h7 : k * R ≤ G ^ 7 := by
      calc k * R ≤ G ^ 2 * G ^ 5 := mul_le_mul w009056 w889387 w221876 (by positivity)
        _ = G ^ 7 := by ring
    have w376869 : G ^ 8 = G * G ^ 7 := by ring
    have w532894 : 1 ≤ G ^ 7 := one_le_pow₀ w417284
    have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 7)
    rw [w376869]; linarith
  have w863994 : k + 1 ≤ G ^ 3 := by
    have h3 : G ^ 3 = G * G ^ 2 := by ring
    have h21 : 1 ≤ G ^ 2 := one_le_pow₀ w417284
    have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 2)
    rw [h3]; linarith
  have w894817 : l * B ≤ G ^ 2 := by
    calc l * B ≤ l * (l * S) := mul_le_mul_of_nonneg_left hB w308160
      _ = l ^ 2 * S := by ring
      _ ≤ G * G := mul_le_mul w726199 w315607 (by linarith) w736210
      _ = G ^ 2 := by ring
  have hX : k * (l * B) ≤ G ^ 4 := by
    calc k * (l * B) ≤ k * G ^ 2 := mul_le_mul_of_nonneg_left w894817 w532320
      _ ≤ G ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_right w009056 (by positivity)
      _ = G ^ 4 := by ring
  have w502370 : Real.log (2 * k * (k * R + 1)) ≤ G ^ 11 := by
    have hpos : 0 ≤ 2 * k * (k * R + 1) := by positivity
    have hb : 2 * k * (k * R + 1) ≤ G ^ 11 := by
      have w754179 : k * (k * R + 1) ≤ G ^ 10 := by
        calc k * (k * R + 1) ≤ G ^ 2 * G ^ 8 := mul_le_mul w009056 hKG hK0 (by positivity)
          _ = G ^ 10 := by ring
      calc 2 * k * (k * R + 1) = 2 * (k * (k * R + 1)) := by ring
        _ ≤ G * G ^ 10 := mul_le_mul (by linarith) w754179 (by positivity) w736210
        _ = G ^ 11 := by ring
    exact (Real.log_le_self hpos).trans hb
  have w422760 : Real.log Q ≤ G := by
    have h : S ^ (1 / 4 : ℝ) ≤ S ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
    rw [Real.rpow_one] at h
    linarith
  have w890963 : Real.log k ≤ G ^ 2 := (Real.log_le_self w532320).trans w009056
  have hY : Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k ≤ G ^ 12 := by
    have w633919 : G ≤ G ^ 11 := le_self_pow₀ w417284 (by norm_num)
    have w129781 : G ^ 2 ≤ G ^ 11 := pow_le_pow_right₀ w417284 (by norm_num)
    have h12 : G ^ 12 = G * G ^ 11 := by ring
    have h := mul_le_mul_of_nonneg_right (by linarith : (3 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 11)
    rw [h12]; linarith
  have hK2 : (k * R + 1) ^ 2 ≤ G ^ 16 := by
    calc (k * R + 1) ^ 2 ≤ (G ^ 8) ^ 2 := pow_le_pow_left₀ hK0 hKG 2
      _ = G ^ 16 := by ring
  have w512847 : k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k) ≤ G ^ 29 := by
    have h1 : (k * R + 1) ^ 2 *
        (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k) ≤ G ^ 28 := by
      calc _ ≤ (k * R + 1) ^ 2 * G ^ 12 := mul_le_mul_of_nonneg_left hY (by positivity)
        _ ≤ G ^ 16 * G ^ 12 := mul_le_mul_of_nonneg_right hK2 (by positivity)
        _ = G ^ 28 := by ring
    have h4 : G ^ 4 ≤ G ^ 28 := pow_le_pow_right₀ w417284 (by norm_num)
    have w846214 : G ^ 29 = G * G ^ 28 := by ring
    have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 28)
    rw [w846214]; linarith
  have hN : (k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) +
      (k * R + 1) ^ 2 * (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))
      ≤ 8000 * G ^ 56 := by
    have hA : 2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
        (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k)) ≤ 2000 * G ^ 45 := by
      calc _ ≤ 2000 * (k * R + 1) ^ 2 * G ^ 29 := mul_le_mul_of_nonneg_left w512847 (by positivity)
        _ ≤ 2000 * G ^ 16 * G ^ 29 := by gcongr
        _ = 2000 * G ^ 45 := by ring
    have hA' : 4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
        (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))) ≤ 8000 * G ^ 53 := by
      calc _ ≤ 4 * (k * R + 1) * (2000 * G ^ 45) := mul_le_mul_of_nonneg_left hA (by positivity)
        _ ≤ 4 * G ^ 8 * (2000 * G ^ 45) := by gcongr
        _ = 8000 * G ^ 53 := by ring
    calc _ ≤ (k + 1) * (8000 * G ^ 53) := mul_le_mul_of_nonneg_left hA' (by positivity)
      _ ≤ G ^ 3 * (8000 * G ^ 53) := by gcongr
      _ = 8000 * G ^ 56 := by ring
  have w437587 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have w024144 : 0 < S ^ 9 := by positivity
  have w234599 : w809109 ≤ S := by
    rcases le_or_gt w809109 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num)).trans w384665
  have hc0 : 0 ≤ w809109 := w579870.trans hdc
  have w344235 : d * w809109 / 1000 ≤ G ^ 2 := by
    have h1 : d * w809109 ≤ S * S := mul_le_mul (hdc.trans w234599) w234599 hc0 (by linarith)
    have h2 : S * S ≤ G ^ 2 := by
      rw [sq]; exact mul_le_mul w315607 w315607 (by linarith) w736210
    have h3 : 0 ≤ d * w809109 := mul_nonneg w579870 hc0
    linarith
  have hfin : G ^ 2 * (8000 * G ^ 56) * S ^ 9 ≤ Λ := by
    have w004267 : S ^ 9 ≤ G ^ 9 := pow_le_pow_left₀ (by linarith) w315607 9
    have w683697 : 8000 ≤ G ^ 2 := by linarith
    calc G ^ 2 * (8000 * G ^ 56) * S ^ 9 ≤ G ^ 2 * (G ^ 2 * G ^ 56) * G ^ 9 := by gcongr
      _ = G ^ 69 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ w417284 (by norm_num)
      _ ≤ Λ := hΛ
  have w614570 : 0 ≤ d * w809109 / 1000 := by have := mul_nonneg w579870 hc0; linarith
  have key : d * w809109 / 1000 * ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) ≤ G ^ 2 * (8000 * G ^ 56) := by
    rcases le_total 0 ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) with h | h
    · exact mul_le_mul w344235 hN h (by positivity)
    · have h1 : d * w809109 / 1000 * ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos w614570 h
      have h2 : 0 ≤ G ^ 2 * (8000 * G ^ 56) := by positivity
      linarith
  have hrw : (k + 1) * (d * (4 * (k * R + 1) * (w809109 / 1000 * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) / Λ) =
      d * w809109 / 1000 * ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) / Λ := by ring
  rw [hrw, div_le_iff₀ w437587, inv_mul_eq_div, le_div_iff₀ w024144]
  calc _ ≤ G ^ 2 * (8000 * G ^ 56) * S ^ 9 := mul_le_mul_of_nonneg_right key w024144.le
    _ ≤ Λ := hfin

theorem w312034 {S L l a lq k R d w809109 : ℝ} (hS : 100 ≤ S) (hL : 2 ≤ L) (w147088 : L ^ 42 ≤ S) (hl : S ^ 60 ≤ l)
    (w787851 : Real.log l ≤ L) (ha0 : 0 ≤ a) (ha : a ≤ 4 * S ^ (-(1 / 2) : ℝ)) (w190203 : 0 ≤ lq)
    (hq : lq ≤ S ^ (1 / 4 : ℝ)) (w809222 : 3 ≤ k) (w394241 : k ≤ L ^ 2) (hR1 : 1 ≤ R) (hR : R ≤ 100 * l * L ^ 2 + 4)
    (w110546 : 1 ≤ d) (hdc : d ≤ w809109) (w916902 : w809109 ≤ L) :
    (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) + w809109 * k ^ 3 * R ^ 2 * Real.log (4 * d * k ^ 2 * R)) /
      (k * l) ≤ l * L ^ 42 := by
  have w471743 : L ^ 40 ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) w147088
  have h0 := w883580.w270893 hS hL w471743 hl w787851 ha0 ha w190203 hq w809222 w394241 hR1 hR
  have w239942 : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) hl
  have w794563 : 0 < k * l := by positivity
  rw [div_le_iff₀ w794563] at h0 ⊢
  have hT : 0 ≤ 20 * k ^ 2 * (l * a + 4) * (l + l * a + 4) := by positivity
  have w859713 : 36 ≤ 4 * k ^ 2 * R := by nlinarith
  have w502370 : 1 ≤ Real.log (4 * k ^ 2 * R) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have w714531 : Real.log (4 * d * k ^ 2 * R) = Real.log (4 * k ^ 2 * R) + Real.log d := by
    rw [show 4 * d * k ^ 2 * R = (4 * k ^ 2 * R) * d by ring, Real.log_mul (by positivity) (by positivity)]
  have w690953 : 0 ≤ Real.log d := Real.log_nonneg w110546
  have w760782 : Real.log d ≤ L := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hc0 : 0 ≤ w809109 := by linarith
  have hA : w809109 * (Real.log (4 * k ^ 2 * R) + Real.log d) ≤ 2000 * L ^ 2 * Real.log (4 * k ^ 2 * R) := by
    have h1 : w809109 * (Real.log (4 * k ^ 2 * R) + Real.log d) ≤ L * (Real.log (4 * k ^ 2 * R) + L) :=
      mul_le_mul w916902 (by linarith) (by positivity) (by linarith)
    have h2 : L * Real.log (4 * k ^ 2 * R) ≤ L ^ 2 * Real.log (4 * k ^ 2 * R) := by
      have : L ≤ L ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by linarith)
    have h3 : L ^ 2 ≤ L ^ 2 * Real.log (4 * k ^ 2 * R) := le_mul_of_one_le_right (by positivity) w502370
    have h4 : 0 ≤ L ^ 2 * Real.log (4 * k ^ 2 * R) := by positivity
    nlinarith
  have w532320 : 0 ≤ k ^ 3 * R ^ 2 := by positivity
  have hB' : w809109 * k ^ 3 * R ^ 2 * Real.log (4 * d * k ^ 2 * R) ≤
      L ^ 2 * (2000 * k ^ 3 * R ^ 2 * Real.log (4 * k ^ 2 * R)) := by
    rw [w714531]
    calc w809109 * k ^ 3 * R ^ 2 * (Real.log (4 * k ^ 2 * R) + Real.log d)
        = k ^ 3 * R ^ 2 * (w809109 * (Real.log (4 * k ^ 2 * R) + Real.log d)) := by ring
      _ ≤ k ^ 3 * R ^ 2 * (2000 * L ^ 2 * Real.log (4 * k ^ 2 * R)) := mul_le_mul_of_nonneg_left hA w532320
      _ = _ := by ring
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hC : lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) ≤
      L ^ 2 * (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4))) :=
    le_mul_of_one_le_left (mul_nonneg w190203 hT) hL2
  calc _ ≤ L ^ 2 * (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) +
        2000 * k ^ 3 * R ^ 2 * Real.log (4 * k ^ 2 * R)) := by linarith
    _ ≤ L ^ 2 * (l * L ^ 40 * (k * l)) := mul_le_mul_of_nonneg_left h0 (by positivity)
    _ = l * L ^ 42 * (k * l) := by ring

end w427735
end w883580.Field.v690086
