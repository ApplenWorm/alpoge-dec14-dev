module

public import Mathlib

@[expose] public section

noncomputable section

namespace w920300.Pair

theorem w559600 {T G e : ℝ} (w857782 : 1 ≤ T) (w743664 : T ≤ G) (he0 : 0 < e) (w251178 : e * T ^ 20 ≤ 1) :
    T ≤ G / e ∧ G ≤ G / e ∧ e⁻¹ ≤ G / e ∧ T ^ 21 ≤ G / e ∧ e ≤ 1 := by
  have w404670 : 0 < T := by linarith
  have w787238 : 1 ≤ T ^ 20 := one_le_pow₀ w857782
  have he1 : e ≤ 1 := by nlinarith
  have w417284 : 1 ≤ G := w857782.trans w743664
  have w415612 : G ≤ G / e := by
    rw [le_div_iff₀ he0]
    calc G * e ≤ G * 1 := mul_le_mul_of_nonneg_left he1 (by linarith)
      _ = G := mul_one G
  refine ⟨w743664.trans w415612, w415612, ?_, ?_, he1⟩
  · rw [div_eq_mul_inv]
    calc e⁻¹ = 1 * e⁻¹ := (one_mul _).symm
      _ ≤ G * e⁻¹ := mul_le_mul_of_nonneg_right w417284 (inv_pos.2 he0).le
  · rw [le_div_iff₀ he0]
    calc T ^ 21 * e = T * (e * T ^ 20) := by ring
      _ ≤ T * 1 := mul_le_mul_of_nonneg_left w251178 w404670.le
      _ ≤ G := by linarith

theorem w654355 {x : ℝ} (hx : 0 < x) : Real.log x ≤ x := by
  have := Real.log_le_sub_one_of_pos hx
  linarith

theorem w782095 {T G e L N : ℝ} (w857782 : 1 ≤ T) (w706548 : T * e ≤ 1) (w762939 : T ≤ L) (w932139 : G ≤ L) (w842380 : e⁻¹ ≤ L) (he0 : 0 < e)
    (hL2 : 2 ≤ L) (hN1 : 1 ≤ N) (hN : N ≤ 2 * L) (w417284 : 1 ≤ G) :
    N * (T * G + 2) ≤ 4 * L ^ 3 ∧
      N * (T * G) + 2000 * N * (N * (T * G + 2)) * Real.log (2 * (N * (T * G + 2)) / (T * e)) ≤
        128002 * L ^ 8 ∧
      0 ≤ N * (T * G) + 2000 * N * (N * (T * G + 2)) * Real.log (2 * (N * (T * G + 2)) / (T * e)) := by
  have w404670 : 0 < T := by linarith
  have w262360 : 0 < L := by linarith
  have w038467 : 1 ≤ T * G := by nlinarith
  have w694590 : T * G ≤ L ^ 2 := by rw [sq]; exact mul_le_mul w762939 w932139 (by linarith) w262360.le
  have hS : N * (T * G + 2) ≤ 4 * L ^ 3 := by
    have h1 : T * G + 2 ≤ 2 * L ^ 2 := by nlinarith
    calc N * (T * G + 2) ≤ (2 * L) * (2 * L ^ 2) := mul_le_mul hN h1 (by linarith) (by positivity)
      _ = 4 * L ^ 3 := by ring
  have hS0 : 0 < N * (T * G + 2) := by positivity
  have hx : 0 < 2 * (N * (T * G + 2)) / (T * e) := by positivity
  have w463900 : Real.log (2 * (N * (T * G + 2)) / (T * e)) ≤ 8 * L ^ 4 := by
    refine (w654355 hx).trans ?_
    have h1 : 2 * (N * (T * G + 2)) / (T * e) ≤ 2 * (N * (T * G + 2)) * e⁻¹ := by
      rw [div_eq_mul_inv, mul_inv]
      have : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w857782
      have h2 : 0 ≤ 2 * (N * (T * G + 2)) := by positivity
      have h3 : 0 < e⁻¹ := inv_pos.2 he0
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h3.le this) h2
    have h4 : 2 * (N * (T * G + 2)) * e⁻¹ ≤ (2 * (4 * L ^ 3)) * L :=
      mul_le_mul (by linarith) w842380 (inv_pos.2 he0).le (by positivity)
    calc 2 * (N * (T * G + 2)) / (T * e) ≤ (2 * (4 * L ^ 3)) * L := h1.trans h4
      _ = 8 * L ^ 4 := by ring
  have w823810 : 0 ≤ Real.log (2 * (N * (T * G + 2)) / (T * e)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hA : N * (T * G) ≤ 2 * L ^ 8 := by
    have h1 : N * (T * G) ≤ (2 * L) * L ^ 2 := mul_le_mul hN w694590 (by linarith) (by positivity)
    have h2 : L ^ 3 ≤ L ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hB : 2000 * N * (N * (T * G + 2)) * Real.log (2 * (N * (T * G + 2)) / (T * e)) ≤ 128000 * L ^ 8 := by
    have h1 : N * (N * (T * G + 2)) ≤ (2 * L) * (4 * L ^ 3) := mul_le_mul hN hS hS0.le (by linarith)
    have h2 : N * (N * (T * G + 2)) * Real.log (2 * (N * (T * G + 2)) / (T * e)) ≤
        ((2 * L) * (4 * L ^ 3)) * (8 * L ^ 4) := mul_le_mul h1 w463900 w823810 (by positivity)
    nlinarith
  refine ⟨hS, by linarith, ?_⟩
  have : 0 ≤ N * (N * (T * G + 2)) * Real.log (2 * (N * (T * G + 2)) / (T * e)) := by positivity
  have : 0 ≤ N * (T * G) := by positivity
  nlinarith

theorem w204749 {T N : ℝ} (w857782 : 1 ≤ T) (hN1 : 1 ≤ N) (hN : N ≤ 2 * T) :
    N * (10 * T ^ 6 + 2) ≤ 24 * T ^ 7 ∧
      N * (4000 * T ^ 2) + 2000 * N * (N * (10 * T ^ 6 + 2)) *
        Real.log (2 * (N * (10 * T ^ 6 + 2)) / (T * (T ^ 3)⁻¹)) ≤ 4616000 * T ^ 17 ∧
      0 ≤ N * (4000 * T ^ 2) + 2000 * N * (N * (10 * T ^ 6 + 2)) *
        Real.log (2 * (N * (10 * T ^ 6 + 2)) / (T * (T ^ 3)⁻¹)) := by
  have w404670 : 0 < T := by linarith
  have w240912 : 1 ≤ T ^ 6 := one_le_pow₀ w857782
  have hS : N * (10 * T ^ 6 + 2) ≤ 24 * T ^ 7 := by
    have h1 : 10 * T ^ 6 + 2 ≤ 12 * T ^ 6 := by linarith
    calc N * (10 * T ^ 6 + 2) ≤ (2 * T) * (12 * T ^ 6) := mul_le_mul hN h1 (by positivity) (by positivity)
      _ = 24 * T ^ 7 := by ring
  have hS0 : 0 < N * (10 * T ^ 6 + 2) := by positivity
  have hx : 2 * (N * (10 * T ^ 6 + 2)) / (T * (T ^ 3)⁻¹) = 2 * (N * (10 * T ^ 6 + 2)) * T ^ 2 := by
    field_simp
  have w463900 : Real.log (2 * (N * (10 * T ^ 6 + 2)) / (T * (T ^ 3)⁻¹)) ≤ 48 * T ^ 9 := by
    rw [hx]
    refine (w654355 (by positivity)).trans ?_
    calc 2 * (N * (10 * T ^ 6 + 2)) * T ^ 2 ≤ 2 * (24 * T ^ 7) * T ^ 2 := by gcongr
      _ = 48 * T ^ 9 := by ring
  have w823810 : 0 ≤ Real.log (2 * (N * (10 * T ^ 6 + 2)) / (T * (T ^ 3)⁻¹)) := by
    rw [hx]
    apply Real.log_nonneg
    have : 1 ≤ T ^ 2 := one_le_pow₀ w857782
    nlinarith
  have hA : N * (4000 * T ^ 2) ≤ 8000 * T ^ 17 := by
    have h1 : N * (4000 * T ^ 2) ≤ (2 * T) * (4000 * T ^ 2) := mul_le_mul_of_nonneg_right hN (by positivity)
    have h2 : T ^ 3 ≤ T ^ 17 := pow_le_pow_right₀ w857782 (by norm_num)
    nlinarith
  have hB : 2000 * N * (N * (10 * T ^ 6 + 2)) * Real.log (2 * (N * (10 * T ^ 6 + 2)) / (T * (T ^ 3)⁻¹)) ≤
      4608000 * T ^ 17 := by
    have h1 : N * (N * (10 * T ^ 6 + 2)) ≤ (2 * T) * (24 * T ^ 7) := mul_le_mul hN hS hS0.le (by positivity)
    have h2 : N * (N * (10 * T ^ 6 + 2)) * Real.log (2 * (N * (10 * T ^ 6 + 2)) / (T * (T ^ 3)⁻¹)) ≤
        ((2 * T) * (24 * T ^ 7)) * (48 * T ^ 9) := mul_le_mul h1 w463900 w823810 (by positivity)
    have e : ((2 * T) * (24 * T ^ 7)) * (48 * T ^ 9) = 2304 * T ^ 17 := by ring
    nlinarith
  refine ⟨hS, by linarith, ?_⟩
  have : 0 ≤ N * (N * (10 * T ^ 6 + 2)) * Real.log (2 * (N * (10 * T ^ 6 + 2)) / (T * (T ^ 3)⁻¹)) := by
    positivity
  have : 0 ≤ N * (4000 * T ^ 2) := by positivity
  nlinarith

theorem w829121 {T G e L Λ N : ℝ} (w857782 : 1 ≤ T) (w706548 : T * e ≤ 1) (w762939 : T ≤ L) (w932139 : G ≤ L) (w842380 : e⁻¹ ≤ L)
    (he0 : 0 < e) (w313478 : 10 ^ 8 ≤ L) (hN1 : 1 ≤ N) (hN : N ≤ 2 * L) (w417284 : 1 ≤ G) (hΛ : L ^ 20 ≤ Λ) :
    8 * (N * (T * G + 2)) * N ^ 3 * (N * (T * G) + 2000 * N * (N * (T * G + 2)) *
      Real.log (2 * (N * (T * G + 2)) / (T * e))) / e ^ 3 ≤ Λ := by
  obtain ⟨hS, hI, hI0⟩ := w782095 w857782 w706548 w762939 w932139 w842380 he0 (by linarith) hN1 hN w417284
  have w262360 : 0 < L := by linarith
  rw [div_eq_mul_inv, ← inv_pow]
  have h1 : 8 * (N * (T * G + 2)) * N ^ 3 ≤ 8 * (4 * L ^ 3) * (2 * L) ^ 3 := by
    have : N ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ (by linarith) hN 3
    have : 0 ≤ N * (T * G + 2) := by positivity
    gcongr
  have h2 : 8 * (N * (T * G + 2)) * N ^ 3 * (N * (T * G) + 2000 * N * (N * (T * G + 2)) *
      Real.log (2 * (N * (T * G + 2)) / (T * e))) ≤ 8 * (4 * L ^ 3) * (2 * L) ^ 3 * (128002 * L ^ 8) :=
    mul_le_mul h1 hI hI0 (by positivity)
  have h3 : e⁻¹ ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (inv_pos.2 he0).le w842380 3
  have h4 := mul_le_mul h2 h3 (by positivity) (by positivity)
  have h5 : 8 * (4 * L ^ 3) * (2 * L) ^ 3 * (128002 * L ^ 8) * L ^ 3 = 32768512 * L ^ 17 := by ring
  have w911673 : 32768512 * L ^ 17 ≤ L ^ 20 := by
    have : (10 : ℝ) ^ 24 ≤ L ^ 3 := by
      calc (10 : ℝ) ^ 24 = (10 ^ 8) ^ 3 := by norm_num
        _ ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) w313478 3
    have e : L ^ 20 = L ^ 17 * L ^ 3 := by ring
    rw [e]
    have : 0 ≤ L ^ 17 := by positivity
    nlinarith
  linarith

theorem w803398 {T L Λ N : ℝ} (hT : 10 ^ 10 ≤ T) (hN1 : 1 ≤ N) (hN : N ≤ 2 * T) (w762939 : T ^ 21 ≤ L)
    (hΛ : L ^ 20 ≤ Λ) :
    8 * (N * (10 * T ^ 6 + 2)) * N ^ 3 * (N * (4000 * T ^ 2) + 2000 * N * (N * (10 * T ^ 6 + 2)) *
      Real.log (2 * (N * (10 * T ^ 6 + 2)) / (T * (T ^ 3)⁻¹))) / 1 ^ 3 ≤ Λ := by
  have w857782 : 1 ≤ T := le_trans (by norm_num) hT
  obtain ⟨hS, hI, hI0⟩ := w204749 w857782 hN1 hN
  rw [one_pow, div_one]
  have h1 : 8 * (N * (10 * T ^ 6 + 2)) * N ^ 3 ≤ 8 * (24 * T ^ 7) * (2 * T) ^ 3 := by
    have : N ^ 3 ≤ (2 * T) ^ 3 := pow_le_pow_left₀ (by linarith) hN 3
    have : 0 ≤ N * (10 * T ^ 6 + 2) := by positivity
    gcongr
  have h2 := mul_le_mul h1 hI hI0 (by positivity)
  have h5 : 8 * (24 * T ^ 7) * (2 * T) ^ 3 * (4616000 * T ^ 17) = 7090176000 * T ^ 27 := by ring
  have w911673 : 7090176000 * T ^ 27 ≤ T ^ 420 := by
    have e : T ^ 420 = T ^ 27 * T ^ 393 := by ring
    have h7 : T ≤ T ^ 393 := le_self_pow₀ w857782 (by norm_num)
    rw [e]
    have : 0 ≤ T ^ 27 := by positivity
    nlinarith
  have w376869 : T ^ 420 ≤ L ^ 20 := by
    calc T ^ 420 = (T ^ 21) ^ 20 := by ring
      _ ≤ L ^ 20 := pow_le_pow_left₀ (by positivity) w762939 20
  linarith

theorem w927962 {T c : ℝ} (hc : 0 ≤ c) (hT : c ^ 2 ≤ T) (w857782 : 1 ≤ T) : c / T ≤ T ^ (-(1 / 2 : ℝ)) := by
  have w404670 : 0 < T := by linarith
  rw [Real.rpow_neg w404670.le, ← Real.sqrt_eq_rpow, div_le_iff₀ w404670]
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 w404670
  have hcs : c ≤ Real.sqrt T := Real.le_sqrt_of_sq_le hT
  have hTs : T = Real.sqrt T * Real.sqrt T := (Real.mul_self_sqrt w404670.le).symm
  calc c ≤ Real.sqrt T := hcs
    _ = (Real.sqrt T)⁻¹ * T := by rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hs.ne']; exact hTs

theorem w876219 {T e : ℝ} (w857782 : 1 ≤ T) (he0 : 0 < e) (w251178 : e * T ^ 20 ≤ 1) : e ≤ T⁻¹ := by
  have w404670 : 0 < T := by linarith
  have w739633 : T ≤ T ^ 20 := le_self_pow₀ w857782 (by norm_num)
  have h1 : e * T ≤ 1 := le_trans (mul_le_mul_of_nonneg_left w739633 he0.le) w251178
  calc e = (e * T) * T⁻¹ := by field_simp
    _ ≤ 1 * T⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_pos.2 w404670).le
    _ = T⁻¹ := one_mul _

theorem w745615 {T G e L Λ N : ℝ} (hT : 10 ^ 10 ≤ T) (w706548 : T * e ≤ 1) (w251178 : e * T ^ 20 ≤ 1) (w762939 : T ≤ L)
    (w972073 : T ^ 21 ≤ L) (w932139 : G ≤ L) (w842380 : e⁻¹ ≤ L) (he0 : 0 < e) (hN1 : 1 ≤ N) (hN : N ≤ 2 * T)
    (w417284 : 1 ≤ G) (hΛ : L ^ 20 ≤ Λ) :
    e + ((N * (T * G) + 2000 * N * (N * (T * G + 2)) * Real.log (2 * (N * (T * G + 2)) / (T * e))) +
        (N * (4000 * T ^ 2) + 2000 * N * (N * (10 * T ^ 6 + 2)) *
          Real.log (2 * (N * (10 * T ^ 6 + 2)) / (T * (T ^ 3)⁻¹))) +
        2000 * (2 * (N * (T * G + 2)) + 2 * (N * (10 * T ^ 6 + 2)) + 2) *
          (2 * (2 * (N * (T * G + 2)) + 2 * (N * (10 * T ^ 6 + 2)) + 2) / e)) / ((L ^ 10)⁻¹ * Λ) ≤
      T ^ (-(1 / 2 : ℝ)) := by
  have w857782 : 1 ≤ T := le_trans (by norm_num) hT
  have w404670 : 0 < T := by linarith
  have w831488 : 1 ≤ L := w857782.trans w762939
  have w262360 : 0 < L := by linarith
  have w957931 : (10 : ℝ) ^ 10 ≤ L := hT.trans w762939
  obtain ⟨hS₁, hI₁, w638233⟩ := w782095 w857782 w706548 w762939 w932139 w842380 he0 (by linarith) hN1 (by linarith) w417284
  obtain ⟨hS₂, hI₂, w757436⟩ := w204749 w857782 hN1 hN
  have w221341 : T ^ 17 ≤ L := (pow_le_pow_right₀ w857782 (by norm_num : 17 ≤ 21)).trans w972073
  have w122025 : T ^ 7 ≤ L := (pow_le_pow_right₀ w857782 (by norm_num : 7 ≤ 21)).trans w972073
  have w643367 : L ≤ L ^ 3 := le_self_pow₀ w831488 (by norm_num)
  have w381279 : 1 ≤ L ^ 3 := one_le_pow₀ w831488
  set w508236 := 2 * (N * (T * G + 2)) + 2 * (N * (10 * T ^ 6 + 2)) + 2 with w773264
  have w773264 : w508236 ≤ 58 * L ^ 3 := by
    rw [w773264]
    linarith
  have w707854 : 0 ≤ w508236 := by positivity
  have w000344 : 2000 * w508236 * (2 * w508236 / e) ≤ 13456000 * L ^ 8 := by
    have h1 : 2000 * w508236 * (2 * w508236 / e) = 4000 * (w508236 * w508236) * e⁻¹ := by ring
    have h2 : w508236 * w508236 ≤ (58 * L ^ 3) * (58 * L ^ 3) := mul_le_mul w773264 w773264 w707854 (by positivity)
    have h3 : 4000 * (w508236 * w508236) * e⁻¹ ≤ 4000 * ((58 * L ^ 3) * (58 * L ^ 3)) * L :=
      mul_le_mul (by linarith) w842380 (inv_pos.2 he0).le (by positivity)
    have h4 : 4000 * ((58 * L ^ 3) * (58 * L ^ 3)) * L = 13456000 * L ^ 7 := by ring
    have h5 : L ^ 7 ≤ L ^ 8 := pow_le_pow_right₀ w831488 (by norm_num)
    linarith
  have w688367 : L ≤ L ^ 8 := le_self_pow₀ w831488 (by norm_num)
  have hnum : (N * (T * G) + 2000 * N * (N * (T * G + 2)) * Real.log (2 * (N * (T * G + 2)) / (T * e))) +
        (N * (4000 * T ^ 2) + 2000 * N * (N * (10 * T ^ 6 + 2)) *
          Real.log (2 * (N * (10 * T ^ 6 + 2)) / (T * (T ^ 3)⁻¹))) + 2000 * w508236 * (2 * w508236 / e) ≤
      20000000 * L ^ 8 := by
    have : T ^ 17 ≤ L ^ 8 := w221341.trans w688367
    linarith
  have hden : L ^ 10 ≤ (L ^ 10)⁻¹ * Λ := by
    rw [le_inv_mul_iff₀ (by positivity)]
    calc L ^ 10 * L ^ 10 = L ^ 20 := by ring
      _ ≤ Λ := hΛ
  have hq : (N * (T * G) + 2000 * N * (N * (T * G + 2)) * Real.log (2 * (N * (T * G + 2)) / (T * e))) +
        (N * (4000 * T ^ 2) + 2000 * N * (N * (10 * T ^ 6 + 2)) *
          Real.log (2 * (N * (10 * T ^ 6 + 2)) / (T * (T ^ 3)⁻¹))) + 2000 * w508236 * (2 * w508236 / e) ≤
      ((L ^ 10)⁻¹ * Λ) * T⁻¹ := by
    have h1 : 20000000 * L ^ 8 ≤ L ^ 10 * T⁻¹ := by
      rw [show L ^ 10 = L ^ 8 * (L * L) by ring]
      have w257914 : 20000000 * T ≤ L * L :=
        mul_le_mul (le_trans (by norm_num) w957931) w762939 w404670.le w262360.le
      have hTi : T * T⁻¹ = 1 := mul_inv_cancel₀ w404670.ne'
      have : 0 ≤ L ^ 8 := by positivity
      have h2 : 20000000 ≤ L * L * T⁻¹ := by
        have := mul_le_mul_of_nonneg_right w257914 (inv_pos.2 w404670).le
        nlinarith
      nlinarith
    have h2 : L ^ 10 * T⁻¹ ≤ ((L ^ 10)⁻¹ * Λ) * T⁻¹ := mul_le_mul_of_nonneg_right hden (inv_pos.2 w404670).le
    linarith
  have w567160 : 0 < (L ^ 10)⁻¹ * Λ := lt_of_lt_of_le (by positivity) hden
  have w762077 : ((N * (T * G) + 2000 * N * (N * (T * G + 2)) * Real.log (2 * (N * (T * G + 2)) / (T * e))) +
        (N * (4000 * T ^ 2) + 2000 * N * (N * (10 * T ^ 6 + 2)) *
          Real.log (2 * (N * (10 * T ^ 6 + 2)) / (T * (T ^ 3)⁻¹))) + 2000 * w508236 * (2 * w508236 / e)) /
        ((L ^ 10)⁻¹ * Λ) ≤ T⁻¹ := by
    rw [div_le_iff₀ w567160]; linarith
  have he : e ≤ T⁻¹ := w876219 w857782 he0 w251178
  have h2 : (2 : ℝ) / T ≤ T ^ (-(1 / 2 : ℝ)) := w927962 (by norm_num) (by nlinarith) w857782
  rw [div_eq_mul_inv] at h2
  linarith

theorem w595755 {T G e L N : ℝ} (hT : 10 ^ 10 ≤ T) (w706548 : T * e ≤ 1) (w251178 : e * T ^ 20 ≤ 1) (he0 : 0 < e)
    (w762939 : T ≤ L) (w972073 : T ^ 21 ≤ L) (w932139 : G ≤ L) (w842380 : e⁻¹ ≤ L) (hN1 : 1 ≤ N) (hN : N ≤ 2 * T)
    (w417284 : 1 ≤ G) :
    2 * (20 * N * (T * e) + 20 * N * (T * (T ^ 3)⁻¹) + 4 * e) +
        √(8 * (2 * (N * (T * G + 2)) + 2 * (N * (10 * T ^ 6 + 2)) + 2) * (L ^ 10)⁻¹) +
        (20 * N * (T * e) + e + 0) ≤ T ^ (-(1 / 2 : ℝ)) := by
  have w857782 : 1 ≤ T := le_trans (by norm_num) hT
  have w404670 : 0 < T := by linarith
  have w831488 : 1 ≤ L := w857782.trans w762939
  have w262360 : 0 < L := by linarith
  have hTi : T * T⁻¹ = 1 := mul_inv_cancel₀ w404670.ne'
  have he : e ≤ T⁻¹ := w876219 w857782 he0 w251178
  have h1 : 20 * N * (T * e) ≤ T⁻¹ := by
    have w299581 : 40 * T ^ 3 ≤ T ^ 20 := by
      have : (40 : ℝ) ≤ T ^ 17 := le_trans (by norm_num) (hT.trans (le_self_pow₀ w857782 (by norm_num)))
      have e : T ^ 20 = T ^ 17 * T ^ 3 := by ring
      rw [e]; have : 0 ≤ T ^ 3 := by positivity
      nlinarith
    have h2 : 40 * T ^ 3 * e ≤ 1 := by nlinarith
    have h3 : 20 * N * (T * e) ≤ 40 * T ^ 2 * e := by
      have : 20 * N ≤ 40 * T := by linarith
      have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ T * e)
      nlinarith
    have h4 : 40 * T ^ 2 * e = (40 * T ^ 3 * e) * T⁻¹ := by field_simp
    rw [h4] at h3
    nlinarith [inv_pos.2 w404670]
  have h2 : 20 * N * (T * (T ^ 3)⁻¹) ≤ 40 * T⁻¹ := by
    have e1 : T * (T ^ 3)⁻¹ = T⁻¹ * T⁻¹ := by field_simp
    rw [e1]
    have : 20 * N ≤ 40 * T := by linarith
    have hi : 0 ≤ T⁻¹ * T⁻¹ := by positivity
    calc 20 * N * (T⁻¹ * T⁻¹) ≤ 40 * T * (T⁻¹ * T⁻¹) := mul_le_mul_of_nonneg_right this hi
      _ = 40 * T⁻¹ := by field_simp
  have h3 : √(8 * (2 * (N * (T * G + 2)) + 2 * (N * (10 * T ^ 6 + 2)) + 2) * (L ^ 10)⁻¹) ≤ T⁻¹ := by
    have hS : 8 * (2 * (N * (T * G + 2)) + 2 * (N * (10 * T ^ 6 + 2)) + 2) ≤ L ^ 8 := by
      obtain ⟨hS₁, -, -⟩ := w782095 w857782 w706548 w762939 w932139 w842380 he0 (by nlinarith) hN1 (by linarith) w417284
      obtain ⟨hS₂, -, -⟩ := w204749 w857782 hN1 hN
      have w122025 : T ^ 7 ≤ L := (pow_le_pow_right₀ w857782 (by norm_num : 7 ≤ 21)).trans w972073
      have w643367 : L ≤ L ^ 3 := le_self_pow₀ w831488 (by norm_num)
      have w381279 : 1 ≤ L ^ 3 := one_le_pow₀ w831488
      have h5 : 464 * L ^ 3 ≤ L ^ 8 := by
        have : (464 : ℝ) ≤ L ^ 5 := le_trans (by norm_num) ((hT.trans w762939).trans (le_self_pow₀ w831488 (by norm_num)))
        have e : L ^ 8 = L ^ 5 * L ^ 3 := by ring
        rw [e]; have : 0 ≤ L ^ 3 := by positivity
        nlinarith
      linarith
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc 8 * (2 * (N * (T * G + 2)) + 2 * (N * (10 * T ^ 6 + 2)) + 2) * (L ^ 10)⁻¹ ≤ L ^ 8 * (L ^ 10)⁻¹ :=
          mul_le_mul_of_nonneg_right hS (by positivity)
      _ = (L ^ 2)⁻¹ := by field_simp
      _ ≤ (T ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ w404670.le w762939 2)
      _ = T⁻¹ ^ 2 := by rw [inv_pow]
  have h5 : (93 : ℝ) / T ≤ T ^ (-(1 / 2 : ℝ)) := w927962 (by norm_num) (by nlinarith) w857782
  rw [div_eq_mul_inv] at h5
  linarith

end w920300.Pair
