module

public import P.M23067

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.w498504

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

theorem w548224 {Θ w779472 m κ w900349 w730348 : ℝ} (hΘ : 100 ≤ Θ) (hCs : 0 ≤ w779472) (w052934 : w779472 + 2 ≤ Θ) (hm1 : 1 ≤ m)
    (w394628 : m ≤ Θ) (w169478 : 1 ≤ κ) (w263410 : κ ≤ Θ) (w048902 : 0 ≤ w900349) (w160814 : w900349 ≤ Θ) (w308160 : 0 ≤ w730348)
    (hl : w730348 ≤ Θ ^ 2) : κ * (m + 1) * (w900349 + (w779472 + 2) * m + (w779472 + 2) * w730348) + 1 ≤ (Θ ^ 3) ^ 2 := by
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w096747 : 0 ≤ w900349 + (w779472 + 2) * m + (w779472 + 2) * w730348 := by positivity
  have h1 : (w779472 + 2) * m ≤ Θ * Θ := mul_le_mul w052934 w394628 (by linarith) (by linarith)
  have h2 : (w779472 + 2) * w730348 ≤ Θ * Θ ^ 2 := mul_le_mul w052934 hl w308160 (by linarith)
  have h3 : Θ ≤ Θ ^ 3 := le_self_pow₀ w650868 (by norm_num)
  have e1 : Θ * Θ ^ 2 = Θ ^ 3 := by ring
  have h4 : Θ * Θ ≤ Θ ^ 3 := by nlinarith
  have w660186 : w900349 + (w779472 + 2) * m + (w779472 + 2) * w730348 ≤ 3 * Θ ^ 3 := by linarith
  have h5 : κ * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul w263410 (by linarith) (by linarith) (by linarith)
  have w911673 : κ * (m + 1) * (w900349 + (w779472 + 2) * m + (w779472 + 2) * w730348) ≤ Θ * (2 * Θ) * (3 * Θ ^ 3) :=
    mul_le_mul h5 w660186 w096747 (by positivity)
  have h7 : (1 : ℝ) ≤ Θ ^ 5 := one_le_pow₀ w650868
  have w376869 : 100 * Θ ^ 5 ≤ Θ * Θ ^ 5 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have e2 : Θ * (2 * Θ) * (3 * Θ ^ 3) = 6 * Θ ^ 5 := by ring
  have w694113 : (Θ ^ 3) ^ 2 = Θ * Θ ^ 5 := by ring
  linarith

theorem w654594 {T h : ℝ} (hT : 10 ^ 10 ≤ T) (w112154 : T ≤ h) (hw : ∃ ω : v052466, (h * T) ^ 1260 ≤ ω.Λ) :
    w142918 ((h * T) ^ 9) (T ^ 2) T⁻¹ := by
  have w857782 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have w404670 : (0 : ℝ) < T := by linarith
  have w420040 : (1 : ℝ) ≤ h := by linarith
  have w646872 : T * T ≤ h * T := mul_le_mul_of_nonneg_right w112154 w404670.le
  have w414016 : T ≤ T * T := le_mul_of_one_le_left w404670.le w857782
  have w306346 : (1 : ℝ) ≤ h * T := by linarith
  have w944431 : (10 : ℝ) ^ 10 ≤ T ^ 2 := by rw [sq]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : h * T ≤ (h * T) ^ 9 := le_self_pow₀ w306346 (by norm_num)
    linarith
  · linarith
  · have h1 : T ^ 2 ≤ (h * T) ^ 2 := pow_le_pow_left₀ (by positivity) (le_trans w414016 w646872) 2
    have h2 : (h * T) ^ 2 ≤ (h * T) ^ 9 := pow_le_pow_right₀ w306346 (by norm_num)
    linarith
  · have h1 : (T ^ 2) ^ 8 ≤ (T * T) ^ 9 := by
      have e1 : (T ^ 2) ^ 8 = T ^ 16 := by ring
      have e2 : (T * T) ^ 9 = T ^ 18 := by ring
      rw [e1, e2]; exact pow_le_pow_right₀ w857782 (by norm_num)
    have h2 : (T * T) ^ 9 ≤ (h * T) ^ 9 := pow_le_pow_left₀ (by positivity) w646872 9
    linarith
  · rw [one_div]; exact inv_anti₀ w404670 (by rw [sq]; exact w414016)
  · exact inv_le_one_of_one_le₀ w857782
  · obtain ⟨ω, hω⟩ := hw
    exact ⟨ω, by rw [← pow_mul]; exact hω⟩

theorem w362681 {T h : ℝ} (hT : 10 ^ 10 ≤ T) (w112154 : T ≤ h) : 10 * (h * T ^ 16) ≤ (h * T) ^ 9 / 10 ^ 9 := by
  have w857782 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have w376869 : T ^ 8 ≤ h ^ 8 := pow_le_pow_left₀ (by linarith) w112154 8
  have h0 : 0 ≤ h * T ^ 16 := mul_nonneg (by linarith) (by positivity)
  have hA : h * T ^ 17 ≤ (h * T) ^ 9 := by
    have e1 : (h * T) ^ 9 = h * h ^ 8 * T ^ 9 := by ring
    have e2 : h * T ^ 17 = h * T ^ 8 * T ^ 9 := by ring
    rw [e1, e2]
    have w767044 : 0 ≤ h := by linarith
    have := mul_le_mul_of_nonneg_left w376869 w767044
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have e : h * T ^ 17 = (h * T ^ 16) * T := by ring
  have hB : (h * T ^ 16) * 10 ^ 10 ≤ (h * T ^ 16) * T := mul_le_mul_of_nonneg_left hT h0
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

theorem w363858 {a σ L Θ : ℝ} (hΘ : 100 ≤ Θ) (ha0 : 0 ≤ a) (ha : a ≤ 2 * Θ ^ 2) (w732630 : 0 ≤ σ)
    (hσ : σ ≤ Θ ^ 3) (w262360 : 0 ≤ L) (hL : L ≤ 2 * Θ) : a * σ * (1 + L) ≤ Θ ^ 7 := by
  have w423507 : (0 : ℝ) ≤ Θ := by linarith
  have h1 : a * σ ≤ 2 * Θ ^ 2 * Θ ^ 3 := mul_le_mul ha hσ w732630 (by positivity)
  have h2 : a * σ * (1 + L) ≤ 2 * Θ ^ 2 * Θ ^ 3 * (3 * Θ) := mul_le_mul h1 (by linarith) (by linarith) (by positivity)
  have h3 : 100 * Θ ^ 6 ≤ Θ * Θ ^ 6 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have e1 : 2 * Θ ^ 2 * Θ ^ 3 * (3 * Θ) = 6 * Θ ^ 6 := by ring
  have e2 : Θ ^ 7 = Θ * Θ ^ 6 := by ring
  have h4 : (0 : ℝ) ≤ Θ ^ 6 := by positivity
  linarith

theorem w693106 {a o : ℝ} (ha : 1 ≤ a) (h0 : 0 ≤ o) (h1 : o ≤ 1) : (a + o + 1) ^ 2 ≤ 9 * a ^ 2 := by
  have : a + o + 1 ≤ 3 * a := by linarith
  have h2 : (a + o + 1) ^ 2 ≤ (3 * a) ^ 2 := pow_le_pow_left₀ (by linarith) this 2
  linarith [show (3 * a) ^ 2 = 9 * a ^ 2 by ring]

theorem w981063 {ϖ w254209 w438876 Θ X R : ℝ} (hϖ : 1 ≤ ϖ) (w383486 : 0 ≤ w254209) (w184270 : w254209 ≤ Θ ^ 7) (w143224 : 0 ≤ w438876)
    (w774830 : w438876 ≤ 1) (hΘ : 100 ≤ Θ) (hX : Θ ^ 8 ≤ X) (hR : ϖ * X ≤ R) : ϖ * (4 * w254209 + 4 * w438876 + 2) + 4 ≤ R := by
  have h7 : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have w532894 : (1 : ℝ) ≤ Θ ^ 7 := one_le_pow₀ (by linarith)
  have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
  have h1 : 4 * w254209 + 4 * w438876 + 6 ≤ X := by linarith
  have h2 : ϖ * (4 * w254209 + 4 * w438876 + 6) ≤ ϖ * X := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : ϖ * (4 * w254209 + 4 * w438876 + 6) = ϖ * (4 * w254209 + 4 * w438876 + 2) + 4 * ϖ := by ring
  linarith

theorem w559388 {T w292828 w254209 w438876 Θ : ℝ} (hT : 100 ≤ T) (w099861 : w292828 ≤ T) (w184270 : w254209 ≤ Θ ^ 7) (w774830 : w438876 ≤ 1)
    (w428898 : Θ ^ 8 ≤ T) (hΘ : 100 ≤ Θ) : w292828 + 4 * w254209 + 4 * w438876 + 10 ≤ T ^ 2 := by
  have h7 : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
  have h2 : 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT (by linarith)
  rw [sq]; linarith

theorem w904944 {w854751 w094225 V w287700 w736679 T h S : ℝ} (w325805 : 0 ≤ w854751) (w786682 : w854751 ≤ T) (hDz : w094225 ≤ T ^ 14)
    (hV : V ≤ 9 * (h * T ^ 14)) (w428503 : w287700 ≤ T ^ 2) (w214926 : w736679 ≤ T ^ 13) (hT : 100 ≤ T) (hh : 1 ≤ h)
    (h0 : 0 ≤ 10 * w094225 + V + w287700 + w736679) (hS : 10 * (h * T ^ 16) ≤ S) : w854751 * (10 * w094225 + V + w287700 + w736679) ≤ S := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have a1 : T ^ 14 ≤ h * T ^ 14 := le_mul_of_one_le_left (by positivity) hh
  have a2 : T ^ 2 ≤ T ^ 14 := pow_le_pow_right₀ w857782 (by norm_num)
  have a3 : T ^ 13 ≤ T ^ 14 := pow_le_pow_right₀ w857782 (by norm_num)
  have w660186 : 10 * w094225 + V + w287700 + w736679 ≤ 21 * (h * T ^ 14) := by linarith
  have h1 : w854751 * (10 * w094225 + V + w287700 + w736679) ≤ T * (21 * (h * T ^ 14)) := mul_le_mul w786682 w660186 h0 (by linarith)
  have h2 : 0 ≤ h * T ^ 15 := by positivity
  have h3 : 100 * (h * T ^ 15) ≤ T * (h * T ^ 15) := mul_le_mul_of_nonneg_right hT h2
  have e1 : T * (21 * (h * T ^ 14)) = 21 * (h * T ^ 15) := by ring
  have e2 : T * (h * T ^ 15) = h * T ^ 16 := by ring
  linarith

theorem w801520 {Θ X Y Z R' : ℝ} (hΘ : 100 ≤ Θ) (hX1 : 1 ≤ X) (hR : R' ≤ X) (hY : Y ≤ 3 * Θ)
    (w512847 : Z ≤ Θ ^ 7) : 3 * R' + Y + Z + 1 ≤ X * Θ ^ 8 := by
  have h7 : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have w532894 : Θ ≤ Θ ^ 7 := le_self_pow₀ (by linarith) (by norm_num)
  have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
  have w376869 : 4 + 3 * Θ + Θ ^ 7 ≤ Θ ^ 8 := by linarith
  have w004267 : X * (4 + 3 * Θ + Θ ^ 7) ≤ X * Θ ^ 8 := mul_le_mul_of_nonneg_left w376869 (by linarith)
  have w754179 : 1 * (1 + 3 * Θ + Θ ^ 7) ≤ X * (1 + 3 * Θ + Θ ^ 7) :=
    mul_le_mul_of_nonneg_right hX1 (by positivity)
  nlinarith

theorem w301640 {w094225 w854751 A B w287700 w736679 T w268332 Θ : ℝ} (hDz : w094225 ≤ T ^ 14) (hP : w854751 * A ≤ B)
    (hX1 : w854751 * w287700 ≤ Θ * T ^ 2) (hX2 : w854751 * w736679 ≤ Θ * T ^ 13) (w214926 : w736679 ≤ T ^ 13) (w671688 : Θ ≤ T)
    (hT : 100 ≤ T) (w236722 : T ^ 15 ≤ w268332) : 10 * w094225 + w854751 * (A + w287700 + w736679) + w736679 ≤ B + w268332 := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have a1 : Θ * T ^ 2 ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right w671688 (by positivity)
  have a2 : Θ * T ^ 13 ≤ T * T ^ 13 := mul_le_mul_of_nonneg_right w671688 (by positivity)
  have e1 : T * T ^ 2 = T ^ 3 := by ring
  have e2 : T * T ^ 13 = T ^ 14 := by ring
  have a3 : T ^ 3 ≤ T ^ 14 := pow_le_pow_right₀ w857782 (by norm_num)
  have w560602 : T ^ 13 ≤ T ^ 14 := pow_le_pow_right₀ w857782 (by norm_num)
  have w531508 : 100 * T ^ 14 ≤ T * T ^ 14 := mul_le_mul_of_nonneg_right hT (by positivity)
  have w694113 : T * T ^ 14 = T ^ 15 := by ring
  have w033666 : w854751 * (A + w287700 + w736679) = w854751 * A + w854751 * w287700 + w854751 * w736679 := by ring
  have w142267 : (0 : ℝ) ≤ T ^ 14 := by positivity
  linarith

theorem w401922 {Θ T w854751 w201609 m ϖ : ℝ} (hΘ : 100 ≤ Θ) (w404670 : 0 < T) (w671688 : (Θ ^ 4) ^ 50 ≤ T) (w325805 : 0 ≤ w854751)
    (w792005 : w854751 ≤ Θ) (w394628 : m ≤ Θ) (w557209 : 0 ≤ w201609 * (m + 1)) (w906346 : w201609 * (m + 1) ≤ Θ * (2 * Θ))
    (w845218 : 0 < ϖ) (hϖ : T ≤ 3 * ϖ) :
    w854751 * (w201609 * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ) + (2 * (5 * m) + 3) * T⁻¹ ≤ T ^ (-(49 / 50 : ℝ)) := by
  have w179835 : 0 < T⁻¹ := inv_pos.mpr w404670
  have w131113 : 1 / ϖ ≤ 3 * T⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ w845218 w404670]; linarith
  have w671926 : 0 ≤ w201609 * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ := by
    have : 0 ≤ 1 / ϖ := by positivity
    have : 0 ≤ w201609 * (m + 1) * T⁻¹ := mul_nonneg w557209 w179835.le
    linarith
  have w774830 : w201609 * (m + 1) * T⁻¹ ≤ Θ * (2 * Θ) * T⁻¹ := mul_le_mul_of_nonneg_right w906346 w179835.le
  have hA : w201609 * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ ≤ (Θ * (2 * Θ) + 4) * T⁻¹ := by
    have e : (Θ * (2 * Θ) + 4) * T⁻¹ = Θ * (2 * Θ) * T⁻¹ + 4 * T⁻¹ := by ring
    linarith
  have h1 : w854751 * (w201609 * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ) ≤ Θ * ((Θ * (2 * Θ) + 4) * T⁻¹) :=
    mul_le_mul w792005 hA w671926 (by linarith)
  have h2 : (2 * (5 * m) + 3) * T⁻¹ ≤ (10 * Θ + 3) * T⁻¹ := mul_le_mul_of_nonneg_right (by linarith) w179835.le
  have h3 : Θ * (Θ * (2 * Θ) + 4) + (10 * Θ + 3) ≤ Θ ^ 4 := by
    have w747348 : 100 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right hΘ (by positivity)
    have w583709 : Θ ≤ Θ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have e1 : Θ * (Θ * (2 * Θ) + 4) = 2 * Θ ^ 3 + 4 * Θ := by ring
    have e2 : Θ * Θ ^ 3 = Θ ^ 4 := by ring
    linarith
  have h4 : (Θ * (Θ * (2 * Θ) + 4) + (10 * Θ + 3)) * T⁻¹ ≤ Θ ^ 4 * T⁻¹ :=
    mul_le_mul_of_nonneg_right h3 w179835.le
  have hrp : Θ ^ 4 * T⁻¹ ≤ T ^ (-(49 / 50 : ℝ)) := by
    have w857782 : Θ ^ 4 ≤ T ^ (((50 : ℕ) : ℝ)⁻¹) :=
      calc Θ ^ 4 = ((Θ ^ 4) ^ 50) ^ (((50 : ℕ) : ℝ)⁻¹) :=
            (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
        _ ≤ T ^ (((50 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) w671688 (by positivity)
    have h2' : T ^ (((50 : ℕ) : ℝ)⁻¹) * T⁻¹ = T ^ (-(49 / 50 : ℝ)) := by
      rw [← Real.rpow_neg_one T, ← Real.rpow_add w404670]; norm_num
    rw [← h2']; exact mul_le_mul_of_nonneg_right w857782 w179835.le
  have e : Θ * ((Θ * (2 * Θ) + 4) * T⁻¹) + (10 * Θ + 3) * T⁻¹ =
      (Θ * (Θ * (2 * Θ) + 4) + (10 * Θ + 3)) * T⁻¹ := by ring
  linarith

end w920300.Base.w498504
