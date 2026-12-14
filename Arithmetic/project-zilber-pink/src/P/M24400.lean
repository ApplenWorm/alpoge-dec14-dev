module
public import Mathlib

@[expose] public section

noncomputable section
namespace w883580

theorem w865406 {r r₁ N z e e' : ℝ} (hr₁ : 0 ≤ r₁) (w252340 : r₁ ≤ r) (w459478 : r₁ ≤ Real.sqrt (N * z))
    (hN : 1 ≤ N) (hz : 1 ≤ z) (he : 0 < e) (he1 : e ≤ 1 / 100) (hNe : N * e ≤ 1 / 10) (he'0 : 0 ≤ e')
    (w681963 : e' ≤ 1) : r₁ + (2 * e' + 63 * N * e) ≤ Real.sqrt (r ^ 2 + 10 ^ 4 * N ^ 2 * (e' + e) * z) := by
  have w990699 : 1 ≤ N * z := by nlinarith
  have hsq : Real.sqrt (N * z) ≤ N * z := by
    calc Real.sqrt (N * z) ≤ Real.sqrt ((N * z) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = N * z := Real.sqrt_sq (by linarith)
  have hr₁' : r₁ ≤ N * z := w459478.trans hsq
  have hc0 : 0 ≤ 2 * e' + 63 * N * e := by positivity
  rw [Real.le_sqrt (by positivity) (by positivity)]
  have h1 : r₁ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hr₁ w252340 2
  have h2 : r₁ * (2 * e' + 63 * N * e) ≤ (N * z) * (2 * e' + 63 * N * e) :=
    mul_le_mul_of_nonneg_right hr₁' hc0
  have w019828 : 0 ≤ z * e' := by positivity
  have hNN : N ≤ N ^ 2 := by nlinarith
  have w137736 : 1 ≤ N ^ 2 * z := by nlinarith
  have hA : N * (z * e') ≤ N ^ 2 * (z * e') := mul_le_mul_of_nonneg_right hNN w019828
  have hB1 : e' * e' ≤ 1 * e' := mul_le_mul_of_nonneg_right w681963 he'0
  have w347809 : 1 * e' ≤ (N ^ 2 * z) * e' := mul_le_mul_of_nonneg_right w137736 he'0
  have w821773 : e * e ≤ z * e := mul_le_mul_of_nonneg_right (by linarith) he.le
  have hC : N ^ 2 * (e * e) ≤ N ^ 2 * (z * e) := mul_le_mul_of_nonneg_left w821773 (by positivity)
  have hD1 : (N * e') * e ≤ (N * e') * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have w750152 : N * e' ≤ (N ^ 2 * z) * e' := by
    have : N ≤ N ^ 2 * z := by nlinarith
    exact mul_le_mul_of_nonneg_right this he'0
  have w986481 : 0 ≤ N ^ 2 * z * e' := by positivity
  have w056908 : 0 ≤ N ^ 2 * z * e := by positivity
  nlinarith

theorem w071776 {G e N Λ : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (w729139 : 10 * N ≤ G) (hΛ : (G / e) ^ 20 ≤ Λ) :
    8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / e)) /
      (e / 4) ^ 3 ≤ Λ := by
  set S' := N * (G + 2) with hS'
  have w417284 : 1 ≤ G := by linarith
  have w206359 : N ≤ G := by linarith
  have w595136 : 0 ≤ N := by linarith
  have w702513 : 0 < S' := by positivity
  have w267520 : S' ≤ 2 * G ^ 2 := by
    have h1 : N * (G + 2) ≤ G * (G + 2) := mul_le_mul_of_nonneg_right w206359 (by linarith)
    nlinarith
  have hq : 1 ≤ 2 * S' / e := by
    rw [le_div_iff₀ he]; nlinarith
  have w823810 : 0 ≤ Real.log (2 * S' / e) := Real.log_nonneg hq
  have w463900 : Real.log (2 * S' / e) ≤ 2 * S' / e :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  set I := N * G + 2000 * N * S' * Real.log (2 * S' / e) with hI
  have hI0 : 0 ≤ I := by positivity
  have hinner : e * I ≤ 16001 * G ^ 5 := by
    have h1 : e * (N * G) ≤ G ^ 5 := by
      have : e * (N * G) ≤ 1 * (G * G) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right w206359 (by linarith)) (by positivity) (by norm_num)
      have w688451 : G * G ≤ G ^ 5 := by
        have : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ w417284 (by norm_num)
        nlinarith
      linarith
    have h2 : e * (2000 * N * S' * Real.log (2 * S' / e)) ≤ 4000 * N * S' ^ 2 := by
      have : e * (2000 * N * S' * Real.log (2 * S' / e)) ≤ e * (2000 * N * S' * (2 * S' / e)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w463900 (by positivity)) he.le
      calc _ ≤ e * (2000 * N * S' * (2 * S' / e)) := this
        _ = 4000 * N * S' ^ 2 := by field_simp; ring
    have h3 : 4000 * N * S' ^ 2 ≤ 16000 * G ^ 5 := by
      have hS2 : S' ^ 2 ≤ 4 * G ^ 4 := by nlinarith
      have : N * S' ^ 2 ≤ G * (4 * G ^ 4) := mul_le_mul w206359 hS2 (by positivity) (by linarith)
      nlinarith
    calc e * I = e * (N * G) + e * (2000 * N * S' * Real.log (2 * S' / e)) := by rw [hI]; ring
      _ ≤ 16001 * G ^ 5 := by linarith
  have hpre : 8 * S' * N ^ 3 ≤ 16 * G ^ 5 := by
    have w360284 : N ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ w595136 w206359 3
    have : S' * N ^ 3 ≤ (2 * G ^ 2) * G ^ 3 := mul_le_mul w267520 w360284 (by positivity) (by positivity)
    nlinarith
  have w415612 : G ^ 20 ≤ Λ * e ^ 4 := by
    have w278394 : 1 ≤ 1 / e := by rw [le_div_iff₀ he]; linarith
    have h1 : (G / e) ^ 20 * e ^ 4 = G ^ 20 * (1 / e) ^ 16 := by field_simp
    have h2 : G ^ 20 ≤ G ^ 20 * (1 / e) ^ 16 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ w278394)
    have h3 : (G / e) ^ 20 * e ^ 4 ≤ Λ * e ^ 4 := mul_le_mul_of_nonneg_right hΛ (by positivity)
    linarith
  have w833019 : (10 : ℝ) ^ 20 ≤ G ^ 10 := by
    calc (10 : ℝ) ^ 20 = (100 : ℝ) ^ 10 := by norm_num
      _ ≤ G ^ 10 := pow_le_pow_left₀ (by norm_num) hG 10
  have w619423 : 16 * G ^ 5 * (16001 * G ^ 5) * 64 ≤ Λ * e ^ 4 := by
    have : 16 * G ^ 5 * (16001 * G ^ 5) * 64 = 16385024 * G ^ 10 := by ring
    have w739633 : G ^ 20 = G ^ 10 * G ^ 10 := by ring
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  have w728137 : (8 * S' * N ^ 3 * I) * e ≤ 16 * G ^ 5 * (16001 * G ^ 5) := by
    have := mul_le_mul hpre hinner (by positivity) (by positivity)
    calc (8 * S' * N ^ 3 * I) * e = 8 * S' * N ^ 3 * (e * I) := by ring
      _ ≤ _ := this
  have hfin : (8 * S' * N ^ 3 * I) * e ≤ (Λ * (e / 4) ^ 3) * e := by
    have : (Λ * (e / 4) ^ 3) * e = Λ * e ^ 4 / 64 := by ring
    rw [this]; linarith
  exact le_of_mul_le_mul_right hfin he

theorem w894505 {G e N Λ B : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (w729139 : 10 * N ≤ G) (hΛ : (G / e) ^ 20 ≤ Λ) (hB : B ^ 2 ≤ Λ) :
    (B + (N * G + 2000 * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / e)) +
        2000 * (2 * (N * (G + 2)) + 1) * (2 * (2 * (N * (G + 2)) + 1) / (e / 64))) /
      (e ^ 2 / (512 * (2 * (N * (G + 2)) + 1)) * Λ) ≤ 1 / 10 := by
  set M := N * (G + 2) with hM
  set T := 2 * M + 1 with hT
  set I := N * G + 2000 * N * M * Real.log (2 * M / e) with hI
  set W := 2000 * T * (2 * T / (e / 64)) with hW
  have he0 : e ≠ 0 := he.ne'
  have w417284 : 1 ≤ G := by linarith
  have w736210 : 0 ≤ G := by linarith
  have w206359 : N ≤ G := by linarith
  have w595136 : 0 ≤ N := by linarith
  have hM1 : 1 ≤ M := by
    have := mul_le_mul hN (show (1 : ℝ) ≤ G + 2 by linarith) zero_le_one w595136
    linarith
  have w633919 : 2 * G ≤ G ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ G by linarith) w736210
    linarith
  have w625586 : M ≤ 2 * G ^ 2 := by
    have h1 : N * (G + 2) ≤ G * (G + 2) := mul_le_mul_of_nonneg_right w206359 (by linarith)
    linarith
  have w404670 : 0 < T := by linarith
  have w438916 : T ≤ 5 * G ^ 2 := by linarith
  have hq : 1 ≤ 2 * M / e := by rw [le_div_iff₀ he]; linarith
  have w823810 : 0 ≤ Real.log (2 * M / e) := Real.log_nonneg hq
  have w463900 : Real.log (2 * M / e) ≤ 2 * M / e :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) he)).trans (by linarith)
  have hIe : e * I ≤ 16001 * G ^ 5 := by
    have h1 : e * (N * G) ≤ G ^ 5 := by
      have w269466 : N * G ≤ G * G := mul_le_mul_of_nonneg_right w206359 w736210
      have w433687 : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ w417284 (by norm_num)
      have : e * (N * G) ≤ 1 * (N * G) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg w595136 w736210)
      linarith
    have h2 : e * (2000 * N * M * Real.log (2 * M / e)) ≤ 4000 * N * M ^ 2 := by
      have hk : 0 ≤ 2000 * N * M := mul_nonneg (mul_nonneg (by norm_num) w595136) (by linarith)
      have : e * (2000 * N * M * Real.log (2 * M / e)) ≤ e * (2000 * N * M * (2 * M / e)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w463900 hk) he.le
      have heq : e * (2000 * N * M * (2 * M / e)) = 4000 * N * M ^ 2 := by
        field_simp <;> ring
      linarith
    have h3 : 4000 * N * M ^ 2 ≤ 16000 * G ^ 5 := by
      have hM2 : M ^ 2 ≤ (2 * G ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) w625586 2
      have w376228 : M ^ 2 ≤ 4 * G ^ 4 := by linarith
      have : N * M ^ 2 ≤ G * (4 * G ^ 4) := mul_le_mul w206359 w376228 (by positivity) w736210
      linarith
    have hsplit : e * I = e * (N * G) + e * (2000 * N * M * Real.log (2 * M / e)) := by
      rw [hI]; ring
    linarith
  have w706962 : e * W = 256000 * T ^ 2 := by
    rw [hW]; field_simp <;> ring
  have w951818 : 0 < Λ := lt_of_lt_of_le (pow_pos (div_pos (by linarith) he) 20) hΛ
  set s := Real.sqrt Λ with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = Λ := Real.sq_sqrt w951818.le
  have hBs : B ≤ s := (le_abs_self B).trans (Real.abs_le_sqrt hB)
  have hQ : (G / e) ^ 10 ≤ s := by
    have h1 := Real.sqrt_le_sqrt hΛ
    rwa [show (G / e) ^ 20 = ((G / e) ^ 10) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h1
  have hY : G ^ 10 ≤ e ^ 2 * s := by
    have w415612 : G ^ 10 = e ^ 10 * (G / e) ^ 10 := by
      field_simp
    have w500233 : e ^ 10 ≤ e ^ 2 := pow_le_pow_of_le_one he.le (by linarith) (by norm_num)
    calc G ^ 10 = e ^ 10 * (G / e) ^ 10 := w415612
      _ ≤ e ^ 2 * (G / e) ^ 10 := mul_le_mul_of_nonneg_right w500233 (by positivity)
      _ ≤ e ^ 2 * s := mul_le_mul_of_nonneg_left hQ (by positivity)
  have w966046 : 0 ≤ e * s := mul_nonneg he.le hs0
  have hXY : e ^ 2 * s ≤ e * s := by
    have : e ^ 2 ≤ e := by
      have h := mul_le_mul_of_nonneg_right (show e ≤ 1 by linarith) he.le
      linarith
    exact mul_le_mul_of_nonneg_right this hs0
  have w494524 : G ^ 10 ≤ e * s := hY.trans hXY
  have hP : e * B + e * I + e * W ≤ e * s + 6416001 * G ^ 5 := by
    have h1 : e * B ≤ e * s := mul_le_mul_of_nonneg_left hBs he.le
    have w944431 : T ^ 2 ≤ (5 * G ^ 2) ^ 2 := pow_le_pow_left₀ w404670.le w438916 2
    have w159343 : G ^ 4 ≤ G ^ 5 := pow_le_pow_right₀ w417284 (by norm_num)
    linarith
  have w534712 : 0 ≤ G ^ 5 := pow_nonneg w736210 5
  have w563147 : (e * B + e * I + e * W) * (5120 * T) ≤ (e * s + 6416001 * G ^ 5) * (5120 * T) :=
    mul_le_mul_of_nonneg_right hP (by linarith)
  have w866331 : (e * s + 6416001 * G ^ 5) * (5120 * T) ≤ (e * s + 6416001 * G ^ 5) * (5120 * (5 * G ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have w093538 : (51200 : ℝ) ≤ G ^ 8 :=
    calc (51200 : ℝ) ≤ 100 ^ 8 := by norm_num
      _ ≤ G ^ 8 := pow_le_pow_left₀ (by norm_num) hG 8
  have w800085 : (328499251200 : ℝ) ≤ G ^ 13 :=
    calc (328499251200 : ℝ) ≤ 100 ^ 13 := by norm_num
      _ ≤ G ^ 13 := pow_le_pow_left₀ (by norm_num) hG 13
  have w459039 : 51200 * (G ^ 2 * (e * s)) ≤ G ^ 8 * (G ^ 2 * (e * s)) :=
    mul_le_mul_of_nonneg_right w093538 (mul_nonneg (sq_nonneg G) w966046)
  have w367924 : 328499251200 * G ^ 7 ≤ G ^ 13 * G ^ 7 := mul_le_mul_of_nonneg_right w800085 (pow_nonneg w736210 7)
  have w931733 : G ^ 10 * G ^ 10 ≤ G ^ 10 * (e * s) := mul_le_mul_of_nonneg_left w494524 (pow_nonneg w736210 10)
  have key : e * ((B + I + W) * (5120 * T)) ≤ e * (e ^ 2 * Λ) :=
    calc e * ((B + I + W) * (5120 * T)) = (e * B + e * I + e * W) * (5120 * T) := by ring
      _ ≤ (e * s + 6416001 * G ^ 5) * (5120 * (5 * G ^ 2)) := w563147.trans w866331
      _ ≤ (e * s) * G ^ 10 := by linarith
      _ ≤ (e * s) * (e ^ 2 * s) := mul_le_mul_of_nonneg_left hY w966046
      _ = e * (e ^ 2 * Λ) := by rw [← hss]; ring
  have w137697 : (B + I + W) * (5120 * T) ≤ e ^ 2 * Λ := le_of_mul_le_mul_left key he
  have hD : 0 < e ^ 2 / (512 * T) * Λ := mul_pos (div_pos (pow_pos he 2) (by linarith)) w951818
  rw [div_le_iff₀ hD]
  have w795422 : 1 / 10 * (e ^ 2 / (512 * T) * Λ) = e ^ 2 * Λ / (5120 * T) := by
    field_simp <;> ring
  rw [w795422, le_div_iff₀ (by linarith)]
  exact w137697

end w883580
