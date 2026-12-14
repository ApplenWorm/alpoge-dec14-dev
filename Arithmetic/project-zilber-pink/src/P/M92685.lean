module

public import P.M53389
public import P.M07498
public import P.M47793

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
namespace w765895
open w357961 w357961.w080701 w903466 w904492

theorem w504294 {G x w056814 R T : ℝ} {c' : ℕ} (hT : 100 ≤ T) (w318454 : T ≤ x) (hG : T ≤ G)
    (w106705 : w056814 ≤ x ^ 2) (hR : R ≤ 3 * x ^ 6) :
    (w056814 * G + R) + (w056814 * G + x ^ c') + T ^ 2 + 100 ≤ 8 * G * x ^ (c' + 6) := by
  have hx1 : 1 ≤ x := by linarith
  have w417284 : 1 ≤ G := by linarith
  have hy2 : x ^ 2 ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have w849434 : x ^ 6 ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hyc : x ^ c' ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hy1 : x ≤ x ^ (c' + 6) := by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ c' + 6 by omega)
  have w944431 : T ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) w318454 2
  have hy0 : 0 ≤ x ^ (c' + 6) := by positivity
  have w986095 : x ^ (c' + 6) ≤ G * x ^ (c' + 6) := le_mul_of_one_le_left hy0 w417284
  have w499999 : w056814 * G ≤ x ^ (c' + 6) * G := mul_le_mul_of_nonneg_right (w106705.trans hy2) (by linarith)
  nlinarith

theorem w666748 {x Q R T : ℝ} {c' : ℕ} (hT : 100 ≤ T) (w318454 : T ≤ x) (hQ : Q ≤ x ^ 6)
    (hR : R ≤ 3 * x ^ 6) : (Q + 1 + R) + x ^ c' + T + 100 ≤ 8 * x ^ (c' + 6) := by
  have hx1 : 1 ≤ x := by linarith
  have w849434 : x ^ 6 ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hyc : x ^ c' ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hy1 : x ≤ x ^ (c' + 6) := by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ c' + 6 by omega)
  linarith

theorem w365167 {T : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : (k : ℝ) ≤ T ^ 61) : (k : ℝ) + 2 ≤ T ^ 62 := by
  have w857782 : 1 ≤ T := by linarith
  have w352159 : T ≤ T ^ 61 := by simpa using pow_le_pow_right₀ w857782 (show 1 ≤ 61 by norm_num)
  calc (k : ℝ) + 2 ≤ 2 * T ^ 61 := by linarith
    _ ≤ T * T ^ 61 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = T ^ 62 := by ring

theorem w910941 {T Λ : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : (k : ℝ) ≤ T ^ 61) (hΛ : T ^ 190 ≤ Λ) :
    (k + 2) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 50 := by
  have w857782 : 1 ≤ T := by linarith
  have w404670 : 0 < T := by linarith
  have w050386 := w365167 hT hk
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w437587 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h1 : ((k : ℝ) + 2) * (T ^ 190)⁻¹ ≤ 1 / 100 := by
    have w633874 : 100 ≤ T ^ 128 := hT.trans (by simpa using pow_le_pow_right₀ w857782 (show 1 ≤ 128 by norm_num))
    calc ((k : ℝ) + 2) * (T ^ 190)⁻¹ ≤ T ^ 62 * (T ^ 190)⁻¹ :=
          mul_le_mul_of_nonneg_right w050386 (by positivity)
      _ = (T ^ 128)⁻¹ := by field_simp
      _ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) w633874
  have h2 : ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 100 := by
    have w578897 : (k : ℝ) + 1 ≤ T ^ 62 := by linarith
    have w944431 : T ^ 2 + 1 ≤ 2 * T ^ 2 := by nlinarith
    have hnum : ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1)) ≤ 8 * T ^ 188 := by
      calc ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1))
          ≤ T ^ 62 * (4 * (T ^ 62) ^ 2 * (2 * T ^ 2)) := by gcongr
        _ = 8 * T ^ 188 := by ring
    have w376305 : 800 * T ^ 188 ≤ T ^ 190 := by
      have : (800 : ℝ) ≤ T ^ 2 := by nlinarith
      calc 800 * T ^ 188 ≤ T ^ 2 * T ^ 188 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = T ^ 190 := by ring
    rw [← mul_div_assoc, div_le_iff₀ w437587]
    linarith
  calc ((k : ℝ) + 2) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ)
      = ((k : ℝ) + 2) * (T ^ 190)⁻¹ + ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) := by ring
    _ ≤ 1 / 50 := by linarith

theorem w992820 {T β G e Λ w056814 : ℝ} {c' c k R₀ : ℕ} (hT : 100 ≤ T) (hc : 100 * c' + 100000 ≤ c) (w265974 : 1 ≤ c')
    (hβ : T ^ c ≤ β) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹) (w232560 : T ≤ G) (w927028 : (G / e) ^ 20 ≤ Λ) (w554453 : (β * T) ^ c ≤ Λ)
    (w847779 : 0 ≤ w056814) (w106705 : w056814 ≤ β * T ^ 2) (hk : (k : ℝ) ≤ T ^ 61) (hR₀ : (R₀ : ℝ) ≤ 3 * β * T ^ 6) :
    ((k + 2) * ((w056814 * G + R₀) + (w056814 * G + (β * T) ^ c') + T ^ 2 + 100)) ^ 10 ≤ Λ ∧
    ((k + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)) ^ 80 ≤ Λ ∧
    1 / 10 + (k + 1) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 2 ∧
    (k + 2) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 2 := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w236722 : 1 ≤ T ^ c := one_le_pow₀ w857782
  have w195375 : 1 ≤ β := w236722.trans hβ
  have w318454 : T ≤ β * T := le_mul_of_one_le_left (by linarith) w195375
  have hx1 : 1 ≤ β * T := by linarith
  have w073032 : (β * T) ^ 190 ≤ Λ := (pow_le_pow_right₀ hx1 (by omega)).trans w554453
  have w609081 : T ^ 190 ≤ Λ := (pow_le_pow_left₀ (by linarith) w318454 190).trans w073032
  have w437587 : 0 ≤ Λ := le_trans (by positivity) w609081
  have he1 : e ≤ 1 := he.trans (inv_le_one_of_one_le₀ w236722)
  have w736210 : 0 ≤ G := by linarith
  have w415612 : G ≤ G / e := le_div_self w736210 he0 he1
  have w050386 := w365167 hT hk
  have w133947 : (k : ℝ) + 2 ≤ (β * T) ^ 62 := w050386.trans (pow_le_pow_left₀ (by linarith) w318454 62)
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w117257 : β ≤ β ^ 2 := by nlinarith
  have w991805 : β ≤ β ^ 6 := by simpa using pow_le_pow_right₀ w195375 (show 1 ≤ 6 by norm_num)
  have w500481 : β ^ 2 ≤ β ^ 6 := pow_le_pow_right₀ w195375 (by norm_num)
  have w944431 : (0 : ℝ) ≤ T ^ 2 := by positivity
  have w240912 : (0 : ℝ) ≤ T ^ 6 := by positivity
  have w217980 : w056814 ≤ (β * T) ^ 2 := by
    rw [mul_pow]; exact w106705.trans (mul_le_mul_of_nonneg_right w117257 w944431)
  have w593010 : (R₀ : ℝ) ≤ 3 * (β * T) ^ 6 := by
    rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_right w991805 w240912]
  have hQx : (β * T ^ 2) ^ 2 * T ^ 2 ≤ (β * T) ^ 6 := by
    have : (β * T ^ 2) ^ 2 * T ^ 2 = β ^ 2 * T ^ 6 := by ring
    rw [this, mul_pow]; exact mul_le_mul_of_nonneg_right w500481 w240912
  have w418287 : (8 : ℝ) ≤ β * T := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hS := w504294 (c' := c') hT w318454 w232560 w217980 w593010
    have w671926 : 0 ≤ ((k : ℝ) + 2) * ((w056814 * G + R₀) + (w056814 * G + (β * T) ^ c') + T ^ 2 + 100) := by positivity
    have hA : ((k : ℝ) + 2) * ((w056814 * G + R₀) + (w056814 * G + (β * T) ^ c') + T ^ 2 + 100) ≤
        G * (β * T) ^ (c' + 69) := by
      calc ((k : ℝ) + 2) * ((w056814 * G + R₀) + (w056814 * G + (β * T) ^ c') + T ^ 2 + 100)
          ≤ (β * T) ^ 62 * (8 * G * (β * T) ^ (c' + 6)) := by gcongr
        _ = G * (8 * (β * T) ^ (c' + 68)) := by ring
        _ ≤ G * ((β * T) * (β * T) ^ (c' + 68)) := by gcongr
        _ = G * (β * T) ^ (c' + 69) := by ring
    have w075993 := pow_le_pow_left₀ w671926 hA 10
    have hsq : ((G * (β * T) ^ (c' + 69)) ^ 10) ^ 2 ≤ Λ ^ 2 := by
      calc ((G * (β * T) ^ (c' + 69)) ^ 10) ^ 2 = G ^ 20 * (β * T) ^ (20 * (c' + 69)) := by ring
        _ ≤ (G / e) ^ 20 * (β * T) ^ c :=
          mul_le_mul (pow_le_pow_left₀ w736210 w415612 20) (pow_le_pow_right₀ hx1 (by omega)) (by positivity)
            (by positivity)
        _ ≤ Λ * Λ := mul_le_mul w927028 w554453 (by positivity) w437587
        _ = Λ ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero w437587 ((pow_le_pow_left₀ (by positivity) w075993 2).trans hsq)
  · have hS := w666748 (c' := c') hT w318454 hQx w593010
    have hB0 : 0 ≤ ((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100) := by positivity
    have hB : ((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100) ≤
        (β * T) ^ (c' + 69) := by
      calc ((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)
          ≤ (β * T) ^ 62 * (8 * (β * T) ^ (c' + 6)) := by gcongr
        _ = 8 * (β * T) ^ (c' + 68) := by ring
        _ ≤ (β * T) * (β * T) ^ (c' + 68) := by gcongr
        _ = (β * T) ^ (c' + 69) := by ring
    calc (((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)) ^ 80
        ≤ ((β * T) ^ (c' + 69)) ^ 80 := pow_le_pow_left₀ hB0 hB 80
      _ = (β * T) ^ (80 * (c' + 69)) := by ring
      _ ≤ (β * T) ^ c := pow_le_pow_right₀ hx1 (by omega)
      _ ≤ Λ := w554453
  · have h := w910941 hT hk w609081
    have hε0 : 0 ≤ (T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ := by positivity
    nlinarith
  · have h := w910941 hT hk w609081
    linarith


theorem w877912 {T : ℝ} (hT : 0 < T) (n : ℕ) : Real.sqrt ((T ^ (2 * n))⁻¹) = (T ^ n)⁻¹ := by
  rw [pow_mul', ← inv_pow, Real.sqrt_sq (by positivity)]

theorem v171493 {T : ℝ} (hT : 1 ≤ T) {m n : ℕ} (hmn : m ≤ n) : (T ^ n)⁻¹ ≤ (T ^ m)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ hT hmn)

theorem w084055 {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ (T ^ 600)⁻¹) :
    w176568 x (3 * T ^ 2) ≤ (T ^ 122)⁻¹ := by
  have w404670 : 0 < T := by linarith
  have w857782 : 1 ≤ T := by linarith
  have hx1 : x < 1 := hx.trans_lt (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by norm_num)))
  have hsq : Real.sqrt x ≤ (T ^ 300)⁻¹ := by
    rw [← w877912 w404670 300]
    exact Real.sqrt_le_sqrt hx
  have hH := w371216.w075819 hx0 hx1
  have h1 : x * (3 * T ^ 2) ≤ 3 * (T ^ 598)⁻¹ := by
    calc x * (3 * T ^ 2) ≤ (T ^ 600)⁻¹ * (3 * T ^ 2) := by gcongr
      _ = 3 * (T ^ 598)⁻¹ := by field_simp
  have w678956 : (T ^ 600)⁻¹ ≤ (T ^ 300)⁻¹ := v171493 w857782 (by norm_num)
  have w262134 : (T ^ 598)⁻¹ ≤ (T ^ 300)⁻¹ := v171493 w857782 (by norm_num)
  have w018363 : 6 * (T ^ 300)⁻¹ ≤ (T ^ 244)⁻¹ := by
    have w218298 : (6 : ℝ) ≤ T ^ 56 := by
      have : (100 : ℝ) ≤ T ^ 56 := le_trans hT (by simpa using pow_le_pow_right₀ w857782 (by norm_num : 1 ≤ 56))
      linarith
    have : T ^ 300 = T ^ 244 * T ^ 56 := by ring
    rw [this, mul_inv, ← div_eq_mul_inv, mul_div_assoc', div_le_iff₀ (by positivity)]
    · calc 6 * (T ^ 244)⁻¹ ≤ T ^ 56 * (T ^ 244)⁻¹ := by gcongr
        _ = (T ^ 244)⁻¹ * T ^ 56 := by ring
  have hS : Real.binEntropy x + x * (3 * T ^ 2) ≤ (T ^ 244)⁻¹ := by linarith
  unfold w176568
  rw [← w877912 w404670 122]
  exact Real.sqrt_le_sqrt hS

theorem w290242 {T c : ℝ} (hT : 0 < T) {m n : ℕ} (hc : c ≤ T ^ n) :
    c * (T ^ (m + n))⁻¹ ≤ (T ^ m)⁻¹ := by
  have h1 : c * (T ^ n)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hc
  rw [pow_add, mul_inv]
  calc c * ((T ^ m)⁻¹ * (T ^ n)⁻¹) = (T ^ m)⁻¹ * (c * (T ^ n)⁻¹) := by ring
    _ ≤ (T ^ m)⁻¹ * 1 := by gcongr
    _ = (T ^ m)⁻¹ := mul_one _

theorem w551011 {T c : ℝ} (hT : 0 ≤ T) {m n : ℕ} (hc : c ≤ T ^ n) : c * T ^ m ≤ T ^ (n + m) := by
  rw [pow_add]; exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem w256542 {T c : ℝ} (hT : 100 ≤ T) {n m : ℕ} (hc : c ≤ 100 ^ n) (hnm : n ≤ m) : c ≤ T ^ m :=
  (hc.trans (pow_le_pow_left₀ (by norm_num) hT n)).trans (pow_le_pow_right₀ (by linarith) hnm)

theorem w889719 {T β w453407 : ℝ} {card k : ℕ} (hT : 100 ≤ T) (hβ : T ^ 1000 ≤ β) (hk : (k : ℝ) ≤ T ^ 61)
    (hcard : (card : ℝ) ≤ T) (w635407 : 0 ≤ w453407) (w727537 : w453407 ≤ (T ^ 900)⁻¹) :
    w522369 (β * T ^ 2) T w453407 (β * (T ^ 190)⁻¹) card k ≤ β ^ 2 * T ^ 30 ∧ 8 * card * w453407 ≤ 1 / 2 := by
  have w404670 : 0 < T := by linarith
  have w857782 : 1 ≤ T := by linarith
  have w195375 : 1 ≤ β := le_trans (one_le_pow₀ w857782) hβ
  have w814361 : 0 < β := by linarith
  have hx0 : 0 ≤ 8 * (card : ℝ) * w453407 := by positivity
  have w418287 : 8 * (card : ℝ) * w453407 ≤ 8 * (T ^ 899)⁻¹ := by
    calc 8 * (card : ℝ) * w453407 ≤ 8 * T * (T ^ 900)⁻¹ := by gcongr
      _ = 8 * (T ^ 899)⁻¹ := by
        rw [show T ^ 900 = T * T ^ 899 by ring, mul_inv];      field_simp
  have w376869 : 8 * (T ^ 899)⁻¹ ≤ (T ^ 600)⁻¹ :=
    w290242 (m := 600) (n := 299) w404670 (w256542 (n := 1) hT (by norm_num) (by norm_num))
  have hx : 8 * (card : ℝ) * w453407 ≤ (T ^ 600)⁻¹ := w418287.trans w376869
  refine ⟨?_, ?_⟩
  · have hF := w084055 hT hx0 hx
    have w532320 : (0 : ℝ) ≤ k := by positivity
    have w053627 : (k : ℝ) ^ 2 ≤ T ^ 122 := by
      calc (k : ℝ) ^ 2 ≤ (T ^ 61) ^ 2 := by gcongr
        _ = T ^ 122 := by ring
    have w182318 : (k : ℝ) ^ 2 * w176568 (8 * (card : ℝ) * w453407) (3 * T ^ 2) ≤ 1 := by
      calc (k : ℝ) ^ 2 * w176568 (8 * (card : ℝ) * w453407) (3 * T ^ 2) ≤ T ^ 122 * (T ^ 122)⁻¹ := by
            gcongr; exact Real.sqrt_nonneg _
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have hb2 : 0 ≤ β ^ 2 := by positivity
    have t1 : 10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * (1 + (k : ℝ) ^ 2 * w176568 (8 * (card : ℝ) * w453407) (3 * T ^ 2)) ≤
        β ^ 2 * T ^ 29 := by
      have hc : (2 * 10 ^ 4 : ℝ) * T ^ 8 ≤ T ^ 29 :=
        w551011 (m := 8) (n := 21) w404670.le (w256542 (n := 3) hT (by norm_num) (by norm_num))
      calc 10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * (1 + (k : ℝ) ^ 2 * w176568 (8 * (card : ℝ) * w453407) (3 * T ^ 2))
          ≤ 10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * 2 := by gcongr; linarith
        _ = β ^ 2 * ((2 * 10 ^ 4) * T ^ 8) := by ring
        _ ≤ β ^ 2 * T ^ 29 := by gcongr
    have w968867 : 100 * (k : ℝ) ^ 2 * (β * (T ^ 190)⁻¹) * (β * T ^ 2) * T ≤ β ^ 2 * T ^ 29 := by
      have hc : 100 * T ^ 125 ≤ T ^ 190 := w551011 (m := 125) (n := 65) w404670.le (w256542 (n := 1) hT (by norm_num) (by norm_num))
      have hc' : 100 * T ^ 125 * (T ^ 190)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hc
      have w846214 : (1 : ℝ) ≤ T ^ 29 := one_le_pow₀ w857782
      calc 100 * (k : ℝ) ^ 2 * (β * (T ^ 190)⁻¹) * (β * T ^ 2) * T
          = β ^ 2 * (100 * (k : ℝ) ^ 2 * T ^ 3 * (T ^ 190)⁻¹) := by ring
        _ ≤ β ^ 2 * (100 * T ^ 122 * T ^ 3 * (T ^ 190)⁻¹) := by gcongr
        _ = β ^ 2 * (100 * T ^ 125 * (T ^ 190)⁻¹) := by ring
        _ ≤ β ^ 2 * T ^ 29 := by gcongr; linarith
    have w339947 : 300 * (k : ℝ) ^ 2 * β * T ^ 3 ≤ β ^ 2 * T ^ 29 := by
      have hc : 300 * T ^ 96 ≤ T ^ 98 := w551011 (m := 96) (n := 2) w404670.le (w256542 (n := 2) hT (by norm_num) (by norm_num))
      have w979545 : T ^ 98 ≤ β := le_trans (pow_le_pow_right₀ w857782 (by norm_num)) hβ
      have w009678 : 300 * T ^ 125 ≤ β * T ^ 29 := by
        calc 300 * T ^ 125 = (300 * T ^ 96) * T ^ 29 := by ring
          _ ≤ β * T ^ 29 := by gcongr; linarith
      calc 300 * (k : ℝ) ^ 2 * β * T ^ 3 ≤ 300 * T ^ 122 * β * T ^ 3 := by gcongr
        _ = β * (300 * T ^ 125) := by ring
        _ ≤ β * (β * T ^ 29) := by gcongr
        _ = β ^ 2 * T ^ 29 := by ring
    have w823203 : 10 * (β * T ^ 2) ^ 2 * T ≤ β ^ 2 * T ^ 29 := by
      have hc : (10 : ℝ) * T ^ 5 ≤ T ^ 29 := w551011 (m := 5) (n := 24) w404670.le (w256542 (n := 1) hT (by norm_num) (by norm_num))
      calc 10 * (β * T ^ 2) ^ 2 * T = β ^ 2 * (10 * T ^ 5) := by ring
        _ ≤ β ^ 2 * T ^ 29 := by gcongr
    have w748634 : (1 : ℝ) ≤ β ^ 2 * T ^ 29 := by
      have : (1 : ℝ) ≤ β ^ 2 := one_le_pow₀ w195375
      have w846214 : (1 : ℝ) ≤ T ^ 29 := one_le_pow₀ w857782
      nlinarith
    have w874698 : 5 * (β ^ 2 * T ^ 29) ≤ β ^ 2 * T ^ 30 := by
      have hc : (5 : ℝ) * T ^ 29 ≤ T ^ 30 := w551011 (m := 29) (n := 1) w404670.le (by simp; linarith)
      calc 5 * (β ^ 2 * T ^ 29) = β ^ 2 * (5 * T ^ 29) := by ring
        _ ≤ β ^ 2 * T ^ 30 := by gcongr
    have key : w522369 (β * T ^ 2) T w453407 (β * (T ^ 190)⁻¹) card k =
        10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * (1 + (k : ℝ) ^ 2 * w176568 (8 * (card : ℝ) * w453407) (3 * T ^ 2)) +
        100 * (k : ℝ) ^ 2 * (β * (T ^ 190)⁻¹) * (β * T ^ 2) * T + 300 * (k : ℝ) ^ 2 * β * T ^ 3 +
        10 * (β * T ^ 2) ^ 2 * T + 1 := by
      unfold w522369 w400455; ring
    rw [key]; linarith
  · have h1 : (T ^ 600)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      exact w256542 (n := 1) hT (by norm_num) (by norm_num)
    linarith

theorem w152272 {T e τ w340002 w856897 k q : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 100000 ≤ c) (he0 : 0 < e)
    (he : e ≤ (T ^ c)⁻¹) (hτ : τ ≤ (e / T) ^ 4) (w532320 : 0 ≤ k) (hk : k ≤ T ^ 61) (w190203 : 0 ≤ q) (hq : q ≤ T)
    (hQb : 0 < w340002) (w314142 : w340002 * T ^ c ≤ w856897) : τ / 4 + (k + 2 + q) * w340002 / w856897 ≤ (T ^ 900)⁻¹ := by
  have w404670 : 0 < T := by linarith
  have w857782 : 1 ≤ T := by linarith
  have w236722 : (T ^ c)⁻¹ ≤ (T ^ 1000)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega))
  have w706041 : (T ^ c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w857782)
  have he1 : e ≤ 1 := he.trans w706041
  have w251178 : e / T ≤ e := div_le_self he0.le w857782
  have w939379 : 0 ≤ e / T := by positivity
  have w020018 : τ ≤ e := by
    calc τ ≤ (e / T) ^ 4 := hτ
      _ ≤ (e / T) ^ 1 := pow_le_pow_of_le_one w939379 (w251178.trans he1) (by norm_num)
      _ = e / T := pow_one _
      _ ≤ e := w251178
  have hP : 0 < T ^ c := by positivity
  have w595136 : 0 < w856897 := lt_of_lt_of_le (by positivity) w314142
  have h2 : (k + 2 + q) * w340002 / w856897 ≤ (k + 2 + q) * (T ^ c)⁻¹ := by
    rw [div_le_iff₀ w595136]
    calc (k + 2 + q) * w340002 = (k + 2 + q) * (T ^ c)⁻¹ * (w340002 * T ^ c) := by field_simp
      _ ≤ (k + 2 + q) * (T ^ c)⁻¹ * w856897 := by gcongr
  have w809222 : k + 2 + q ≤ 3 * T ^ 61 := by
    have : T ≤ T ^ 61 := by simpa using pow_le_pow_right₀ w857782 (by norm_num : 1 ≤ 61)
    linarith
  have h4 : 4 * T ^ 61 ≤ T ^ 100 := by
    have := w551011 (m := 61) (n := 39) w404670.le (w256542 (c := 4) (n := 1) hT (by norm_num) (by norm_num))
    simpa using this
  have w850987 : (T ^ 1000)⁻¹ = (T ^ 900)⁻¹ * (T ^ 100)⁻¹ := by
    rw [← mul_inv, ← pow_add]
  have hfin : 4 * T ^ 61 * (T ^ 1000)⁻¹ ≤ (T ^ 900)⁻¹ := by
    rw [w850987]
    calc 4 * T ^ 61 * ((T ^ 900)⁻¹ * (T ^ 100)⁻¹) = (T ^ 900)⁻¹ * (4 * T ^ 61 * (T ^ 100)⁻¹) := by ring
      _ ≤ (T ^ 900)⁻¹ * 1 := by
        gcongr
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact h4
      _ = (T ^ 900)⁻¹ := mul_one _
  have w091767 : 1 ≤ T ^ 61 := one_le_pow₀ w857782
  have hI : 0 ≤ (T ^ 1000)⁻¹ := by positivity
  calc τ / 4 + (k + 2 + q) * w340002 / w856897 ≤ (T ^ 1000)⁻¹ + 3 * T ^ 61 * (T ^ 1000)⁻¹ := by
        have a1 : τ / 4 ≤ (T ^ 1000)⁻¹ := by linarith [w020018.trans (he.trans w236722)]
        have a2 : (k + 2 + q) * (T ^ c)⁻¹ ≤ 3 * T ^ 61 * (T ^ 1000)⁻¹ := by
          gcongr
        linarith
    _ ≤ 4 * T ^ 61 * (T ^ 1000)⁻¹ := by nlinarith
    _ ≤ (T ^ 900)⁻¹ := hfin

end w765895
end w883580
