import P.M09089

noncomputable section
namespace w439130.E.w497490
namespace w193612

def w652317 (b k : ℕ) : ℕ := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
def w145375 (b n k : ℕ) : ℕ := 4 * n * (5 + (b + 2) * w652317 b k + 2 * b)
def w123713 (b n k : ℕ) : ℕ := (3 ^ (25 + b) * w652317 b k ^ (b + 2)) ^ (8 * n ^ 2)
def w370372 (b n k : ℕ) : ℕ := 7 * n * w123713 b n k * b * w652317 b k ^ 3 * w145375 b n k ^ 2

theorem w769341 (b n k : ℕ) :
    w472919 b n k = 100 * b * n * w652317 b k ^ 3 * w145375 b n k * w370372 b n k ^ (2 * b) + 100 := rfl

theorem w589503 (b k : ℕ) : (w652317 b k : ℝ) =
    100 * ((b:ℝ) + 1) * ((k:ℝ) * ((10 ^ 4 * (b:ℝ) ^ 2 * (2 * (b:ℝ)) ^ b) * k + 1)) := by
  unfold w652317; push_cast; ring

theorem w055636 (b n k : ℕ) : (w145375 b n k : ℝ) = 4 * n * (5 + ((b:ℝ) + 2) * (w652317 b k : ℝ) + 2 * b) := by
  unfold w145375; push_cast; ring

theorem w528180 (b n k : ℕ) : (w123713 b n k : ℝ) = ((3:ℝ) ^ (25 + b) * (w652317 b k : ℝ) ^ (b + 2)) ^ (8 * n ^ 2) := by
  unfold w123713; push_cast; ring

theorem w845665 (b n k : ℕ) : (w370372 b n k : ℝ) =
    7 * n * (w123713 b n k : ℝ) * b * (w652317 b k : ℝ) ^ 3 * (w145375 b n k : ℝ) ^ 2 := by
  unfold w370372; push_cast; ring

theorem w763717 (b n k : ℕ) : (w472919 b n k : ℝ) =
    100 * b * n * (w652317 b k : ℝ) ^ 3 * (w145375 b n k : ℝ) * (w370372 b n k : ℝ) ^ (2 * b) + 100 := by
  rw [w769341]; push_cast; ring

theorem w173644 (E e Y P Q : ℝ) (b : ℕ) :
    E ^ 2 * Y ^ (2 * b) * (e ^ 2 * (P ^ b * Q ^ b * Q ^ b)) = (E * e) ^ 2 * (Y ^ 2 * P * Q ^ 2) ^ b := by
  ring

theorem w942304 (Y P Q R : ℝ) (b : ℕ) : (Y * (P * Q * R)) ^ b = Y ^ b * (P ^ b * Q ^ b * R ^ b) := by
  simp only [mul_pow]

theorem w901542 (hC : w048216) {b k : ℕ} (hb : 1 ≤ b) (hk : 1 ≤ k) : 1 ≤ (w652317 b k : ℝ) * w791079 b k := by
  have w457901 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have w942730 : (1:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hc0, hc1⟩ := hC.1 b hb
  have hE := w589503 b k
  have w076856 : 0 < (w652317 b k : ℝ) := by rw [hE]; positivity
  generalize w376090 : (10 ^ 4 * (b:ℝ) ^ 2 * (2 * (b:ℝ)) ^ b) = C at hc1 hE
  have w819175 : 0 ≤ C := hc0.trans hc1
  have w532320 : (0:ℝ) ≤ k := by linarith
  have hK1 : 1 ≤ (k:ℝ) * (C * k + 1) := by nlinarith [mul_nonneg (mul_nonneg w819175 w532320) w532320]
  have h1 : 100 * ((b:ℝ) + 1) ≤ w652317 b k := by rw [hE]; exact le_mul_of_one_le_right (by positivity) hK1
  have h2 : (k:ℝ) * (w981723 b * k + 1) ≤ w652317 b k := by
    rw [hE]
    calc (k:ℝ) * (w981723 b * k + 1) ≤ k * (C * k + 1) := by gcongr
      _ ≤ 100 * ((b:ℝ) + 1) * (k * (C * k + 1)) := le_mul_of_one_le_left (by linarith) (by linarith)
  have hpos : 0 < (k:ℝ) * (w981723 b * k + 1) :=
    mul_pos (by linarith) (by nlinarith [mul_nonneg hc0 w532320])
  have heq : w791079 b k = min 1 (min (1 / (100 * ((b:ℝ) + 1))) ((1 / (k:ℝ)) / (w981723 b * k + 1))) := rfl
  have w159613 : 1 / (w652317 b k : ℝ) ≤ w791079 b k := by
    rw [heq]
    refine le_min ?_ (le_min ?_ ?_)
    · rw [div_le_iff₀ w076856]; linarith
    · exact one_div_le_one_div_of_le (by positivity) h1
    · rw [div_div]; exact one_div_le_one_div_of_le hpos h2
  rw [div_le_iff₀ w076856] at w159613; linarith

theorem w137347 {b n : ℕ} {e E : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (he1 : e ≤ 1)
    (w748464 : 1 ≤ E * e) :
    20 ≤ w378876 b n e ∧ w378876 b n e ≤ 4 * n * (5 + ((b:ℝ) + 2) * E + 2 * b) ∧
      Real.exp (w378876 b n e ^ 2 / 2) ≤ ((3:ℝ) ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2) := by
  have w457901 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have w320690 : 1 / e ≤ E := by rw [div_le_iff₀ he0]; linarith
  have w278394 : 1 ≤ 1 / e := by rw [le_div_iff₀ he0]; linarith
  have w463900 : Real.log (1 / e) ≤ E := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1 / e); linarith
  have w823810 : 0 ≤ Real.log (1 / e) := Real.log_nonneg w278394
  have w317100 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3); linarith
  have w512250 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hA : w378876 b n e = 4 * n * max 5 (Real.sqrt (((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3)) := rfl
  have w242677 : Real.exp (25 + (((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3)) ≤
      (3:ℝ) ^ (25 + b) * E ^ (b + 2) := by
    have h1 : Real.exp 25 ≤ (3:ℝ) ^ 25 := by
      have : Real.exp 25 = Real.exp 1 ^ 25 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 25
    have h2 : Real.exp (((b:ℝ) + 2) * Real.log (1 / e)) = (1 / e) ^ (b + 2) := by
      rw [show ((b:ℝ) + 2) = ((b + 2 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul,
        Real.exp_log (by positivity)]
    have h3 : Real.exp ((b:ℝ) * Real.log 3) = (3:ℝ) ^ b := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [Real.exp_add, Real.exp_add, h2, h3, pow_add (3:ℝ) 25 b]
    calc Real.exp 25 * ((1 / e) ^ (b + 2) * 3 ^ b) ≤ 3 ^ 25 * (E ^ (b + 2) * 3 ^ b) := by gcongr
      _ = 3 ^ 25 * 3 ^ b * E ^ (b + 2) := by ring
  generalize w859586 : ((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3 = L at hA w242677
  have w262360 : 0 ≤ L := by
    rw [← w859586]; exact add_nonneg (mul_nonneg (by positivity) w823810) (mul_nonneg (by positivity) w512250)
  have w642148 : L ≤ ((b:ℝ) + 2) * E + 2 * b := by
    have h1 := mul_le_mul_of_nonneg_left w463900 (by positivity : (0:ℝ) ≤ (b:ℝ) + 2)
    have h2 := mul_le_mul_of_nonneg_left w317100 (by positivity : (0:ℝ) ≤ (b:ℝ))
    rw [← w859586]; linarith
  have hsq : Real.sqrt L ≤ 1 + L := by
    calc Real.sqrt L ≤ Real.sqrt ((1 + L) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 + L := Real.sqrt_sq (by linarith)
  have w390114 : (5:ℝ) ≤ max 5 (Real.sqrt L) := le_max_left _ _
  have hm : max 5 (Real.sqrt L) ≤ 5 + L := max_le (by linarith) (by linarith)
  have w304552 : (max 5 (Real.sqrt L)) ^ 2 ≤ 25 + L := by
    rcases le_total 5 (Real.sqrt L) with h | h
    · rw [max_eq_right h, Real.sq_sqrt w262360]; linarith
    · rw [max_eq_left h]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]; nlinarith
  · rw [hA]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have hA2 : w378876 b n e ^ 2 / 2 ≤ ((8 * n ^ 2 : ℕ) : ℝ) * (25 + L) := by
      rw [hA]; push_cast
      have : (4 * (n:ℝ) * max 5 (Real.sqrt L)) ^ 2 / 2 = 8 * (n:ℝ) ^ 2 * (max 5 (Real.sqrt L)) ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left w304552 (by positivity)
    calc Real.exp (w378876 b n e ^ 2 / 2) ≤ Real.exp (((8 * n ^ 2 : ℕ) : ℝ) * (25 + L)) := Real.exp_le_exp.mpr hA2
      _ = Real.exp (25 + L) ^ (8 * n ^ 2) := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le w242677 _

theorem w176284 {b n : ℕ} {e E Ab H : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (w748464 : 1 ≤ E * e)
    (w308555 : 20 ≤ w378876 b n e) (w282253 : w378876 b n e ≤ Ab) (w523757 : 1 ≤ H * Real.exp (-(w378876 b n e) ^ 2 / 2)) :
    1 ≤ (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ b * w224414 b n e := by
  have w457901 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [w224414, w410798, w381535]
  generalize w817546 : w378876 b n e = A at w308555 w282253 w523757 ⊢
  generalize w631137 : Real.exp (-A ^ 2 / 2) = Z at w523757 ⊢
  have w671926 : 0 < A := by linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have w055743 : (b:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have w143865 : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have key : 7 * n * H * b * E ^ 3 * Ab ^ 2 * (Z / (2 * Real.pi * n) * (e * (e / A)) * (e / A / b))
      = 7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 3 * (Ab / A) ^ 2 := by
    field_simp
    try ring
  calc (1:ℝ) ≤ (7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 3 * (Ab / A) ^ 2) ^ b := by
        apply one_le_pow₀
        refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le ?_ w523757) (one_le_pow₀ w748464)) (one_le_pow₀ ?_)
        · rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
        · rw [le_div_iff₀ w671926]; linarith
    _ = (7 * n * H * b * E ^ 3 * Ab ^ 2 * (Z / (2 * Real.pi * n) * (e * (e / A)) * (e / A / b))) ^ b := by
        rw [key]
    _ = _ := w942304 _ _ _ _ b

theorem w079484 {b n : ℕ} {e E Ab H : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (w748464 : 1 ≤ E * e)
    (hE : 1 ≤ E) (hH : 1 ≤ H)
    (w308555 : 20 ≤ w378876 b n e) (w282253 : w378876 b n e ≤ Ab) (w523757 : 1 ≤ H * Real.exp (-(w378876 b n e) ^ 2 / 2)) :
    (b * n : ℝ) / (e ^ 2 * (w410798 b n e * (e * w381535 b n e) ^ b)) ≤
      b * n * E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) := by
  have w457901 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [w410798, w381535]
  generalize w817546 : w378876 b n e = A at w308555 w282253 w523757 ⊢
  generalize w631137 : Real.exp (-A ^ 2 / 2) = Z at w523757 ⊢
  have w019127 : 0 < Z := by rw [← w631137]; exact Real.exp_pos _
  have w671926 : 0 < A := by linarith
  have w903256 : 1 ≤ Ab := by linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have w055743 : (b:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have w143865 : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hD : 0 < e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b) := by
    have : (0:ℝ) < n := by linarith
    positivity
  have key : E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) *
      (e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b))
      = (E * e) ^ 2 * ((7 * n * H * b * E ^ 3 * Ab ^ 2) ^ 2 * (Z / (2 * Real.pi * n)) * (e * (e / A)) ^ 2) ^ b :=
    w173644 _ _ _ _ _ b
  have w362322 : (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ 2 * (Z / (2 * Real.pi * n)) * (e * (e / A)) ^ 2
      = 7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 4 * (Ab / A) ^ 2 * (7 * n * H * b ^ 2 * E ^ 2 * Ab ^ 2) := by
    field_simp
    try ring
  have h1 : 1 ≤ E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) *
      (e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b)) := by
    rw [key, w362322]
    refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ w748464) (one_le_pow₀ ?_)
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le ?_ w523757) (one_le_pow₀ w748464)) (one_le_pow₀ ?_)) ?_
    · rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
    · rw [le_div_iff₀ w671926]; linarith
    · refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hnR) hH)
        (one_le_pow₀ w457901)) (one_le_pow₀ hE)) (one_le_pow₀ w903256)
  rw [div_le_iff₀ hD]
  have w872332 : (0:ℝ) ≤ b * n := by positivity
  have := mul_le_mul_of_nonneg_left h1 w872332
  linarith

end w193612

set_option maxHeartbeats 1000000 in
open w193612 in
theorem w047735 : w737995 := by
  intro hC b n k hb hn hk
  have w457901 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨he0, he1, -, -⟩ := hC.2 b k hk
  have w748464 := w901542 hC hb hk
  generalize w109029 : (w652317 b k : ℝ) = E at w748464
  have w076856 : (0:ℝ) ≤ E := by rw [← w109029]; positivity
  have hE : 1 ≤ E := by nlinarith [mul_nonneg w076856 (sub_nonneg.2 he1)]
  obtain ⟨w308555, w282253, w311048⟩ := w137347 hb hn he0 he1 w748464
  have w548096 := w055636 b n k
  have w069535 := w528180 b n k
  have w776505 := w845665 b n k
  have hF := w763717 b n k
  rw [w109029] at w548096 w069535 w776505 hF
  rw [← w548096] at w282253
  rw [← w069535] at w311048
  generalize (w145375 b n k : ℝ) = Ab at w282253 w548096 w776505 hF
  generalize (w123713 b n k : ℝ) = H at w311048 w069535 w776505
  generalize (w370372 b n k : ℝ) = Y at w776505 hF
  generalize (w472919 b n k : ℝ) = F at hF ⊢
  generalize he : w791079 b k = e at *
  have w671926 : 0 < w378876 b n e := by linarith
  have w903256 : 1 ≤ Ab := by linarith
  have hX1 : 1 ≤ Real.exp (w378876 b n e ^ 2 / 2) := Real.one_le_exp (by positivity)
  have hH : 1 ≤ H := hX1.trans w311048
  have w523757 : 1 ≤ H * Real.exp (-(w378876 b n e) ^ 2 / 2) := by
    have h0 : Real.exp (w378876 b n e ^ 2 / 2) * Real.exp (-(w378876 b n e) ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, show w378876 b n e ^ 2 / 2 + -(w378876 b n e) ^ 2 / 2 = 0 by ring, Real.exp_zero]
    rw [← h0]; exact mul_le_mul_of_nonneg_right w311048 (Real.exp_pos _).le
  have w573381 := w176284 hb hn he0 w748464 w308555 w282253 w523757
  have hx := w079484 hb hn he0 w748464 hE hH w308555 w282253 w523757
  rw [← w776505] at w573381 hx
  have hY : 1 ≤ Y := by
    rw [w776505]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hnR) hH) w457901)
      (one_le_pow₀ hE)) (one_le_pow₀ w903256)
  have w099323 : 1 ≤ Y ^ b := one_le_pow₀ hY
  have w285317 : 1 ≤ Y ^ (2 * b) := one_le_pow₀ hY
  have w872332 : 1 ≤ (b:ℝ) * n := one_le_mul_of_one_le_of_one_le w457901 hnR
  have w238992 : 1 ≤ E ^ 2 := one_le_pow₀ hE
  have w303042 : 1 ≤ E ^ 3 := one_le_pow₀ hE
  set M := (b:ℝ) * n * E ^ 3 * Ab * Y ^ (2 * b) with hM
  have hF' : F = 100 * M + 100 := by rw [hF, hM]; ring
  have w646646 : Ab ≤ M := by
    have : M = Ab * ((b * n) * E ^ 3 * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by linarith)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le w872332 w303042) w285317)
  have hM1 : Ab * E ≤ M := by
    have : M = Ab * E * ((b * n) * E ^ 2 * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le w872332 w238992) w285317)
  have hM2 : Y ^ b ≤ M := by
    have : M = Y ^ b * ((b * n) * E ^ 3 * Ab * Y ^ b) := by rw [hM, two_mul, pow_add]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le w872332 w303042) w903256) w099323)
  have hM3 : Ab * E ^ 3 ≤ M := by
    have : M = Ab * E ^ 3 * ((b * n) * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le w872332 w285317)
  have w627551 : (b:ℝ) * n * E ^ 2 * Y ^ (2 * b) ≤ M := by
    have : M = (b:ℝ) * n * E ^ 2 * Y ^ (2 * b) * (E * Ab) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hE w903256)
  have w157860 : 1 ≤ Ab / w378876 b n e := by rw [le_div_iff₀ w671926]; linarith
  have w563615 : e / w378876 b n e ≤ 1 := by rw [div_le_iff₀ w671926]; linarith
  have w221587 : 0 ≤ e / w378876 b n e := by positivity
  have w101462 : e * (e / w378876 b n e) ≤ 1 := (mul_le_of_le_one_left w221587 he1).trans w563615
  have w030151 : 0 ≤ e * (e / w378876 b n e) := by positivity
  refine ⟨by linarith, ?_, by linarith, ?_, ?_⟩
  · calc (1:ℝ) ≤ (Ab / w378876 b n e) * (E * e) := one_le_mul_of_one_le_of_one_le w157860 w748464
      _ = Ab * E * (e / w378876 b n e) := by ring
      _ ≤ F * (e / w378876 b n e) := mul_le_mul_of_nonneg_right (by linarith) w221587
  · have w961853 : 0 ≤ w224414 b n e := by nlinarith
    calc (1:ℝ) ≤ Y ^ b * w224414 b n e :=   w573381
      _ = (2 * Y ^ b) * (w224414 b n e /    2) := by ring
      _ ≤ F * (w224414 b n e / 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · apply max_le
    · have hs : w784673 b n e = max 3 (8 / (e * (e * (e / w378876 b n e)))) := rfl
      rw [hs]
      apply max_le (by linarith)
      rw [div_le_iff₀ (by positivity)]
      have w376869 := one_le_mul_of_one_le_of_one_le w157860 (one_le_pow₀ (n := 3) w748464)
      calc (8:ℝ) ≤ 8 * ((Ab / w378876 b n e) * (E * e) ^ 3) := by linarith
        _ = 8 * Ab * E ^ 3 * (e * (e * (e / w378876 b n e))) := by ring
        _ ≤ F * (e * (e * (e / w378876 b n e))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have hs : w177794 b n e = max 2 (|w700949 b n e + e * (e / w378876 b n e)| + 2) := rfl
      have hr : w700949 b n e = max (5 * w381535 b n e)
          (Real.sqrt ((b * n : ℝ) / (e ^ 2 * (w410798 b n e * (e * w381535 b n e) ^ b)))) := rfl
      have w777822 : (0:ℝ) ≤ b * n * E ^ 2 * Y ^ (2 * b) := by positivity
      have hsq : Real.sqrt ((b * n : ℝ) / (e ^ 2 * (w410798 b n e * (e * w381535 b n e) ^ b))) ≤
          1 + b * n * E ^ 2 * Y ^ (2 * b) := by
        calc _ ≤ Real.sqrt ((1 + b * n * E ^ 2 * Y ^ (2 * b)) ^ 2) := Real.sqrt_le_sqrt (hx.trans (by nlinarith [w777822]))
          _ = _ := Real.sqrt_sq (by linarith)
      have w247376 : w381535 b n e ≤ 1 := by unfold w381535; exact w563615
      have w401770 : 0 ≤ w700949 b n e := by rw [hr]; exact le_max_of_le_right (Real.sqrt_nonneg _)
      have hρ : w700949 b n e ≤ 6 + b * n * E ^ 2 * Y ^ (2 * b) := by
        rw [hr]; exact max_le (by linarith) (by linarith)
      rw [hs]
      apply max_le (by linarith)
      rw [abs_of_nonneg (add_nonneg w401770 w030151)]
      linarith

end w439130.E.w497490
