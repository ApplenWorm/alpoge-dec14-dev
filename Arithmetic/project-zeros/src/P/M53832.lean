module

public import P.M29811

@[expose] public section

namespace w920300.w502244.w767491.w056442

theorem w018702 {k : ℕ} (hk : 1 ≤ k) {c cN : ℕ} {t h η ϖ ε w802905 Θ M m S S' η' w931005 A w079416 a : ℝ}
    (ht : 0 < t) (w767044 : 0 ≤ h) (hhk : 16 * h ≤ k * t) (w845218 : 0 ≤ ϖ) (w783453 : ϖ ≤ 1) (hε0 : 0 ≤ ε)
    (w316566 : ε ≤ 1) (w064216 : 0 ≤ w802905) (w362495 : w802905 ≤ 1) (w117014 : 0 < η) (w387727 : η ≤ 1) (w650868 : 1 ≤ Θ)
    (w619423 : 10 ^ 8 * Θ ^ (cN + 1) ≤ Θ ^ c) (hM1 : 1 ≤ M) (w394628 : m ≤ Θ) (hA1 : 1 / 2 ≤ A) (w221372 : 0 ≤ w079416)
    (w350689 : 1 ≤ a) (w158765 : a ≤ 2) (w018422 : 0 ≤ η')
    (w800715 : k * t * (Real.sqrt S' - (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt w802905)) *
      Real.sqrt M) ≤ η')
    (w816854 : w931005 ≤ (k * (t * (Real.sqrt S + (ε + 2 * ϖ + w802905) * Real.sqrt M)) - η') * η' +
      (k * (t * (Real.sqrt S + (ε + 2 * ϖ + w802905) * Real.sqrt M)) - η') ^ 2 / (2 * k))
    (w341115 : 3 / 4 * Real.sqrt S ≤ Real.sqrt S') (hle : Real.sqrt S' ≤ Real.sqrt S) (w898539 : S ≤ m * M)
    (w156420 : k * t * (S - S') / 2 ≤ A * h * w079416 + 2 * h * η * M) :
    Real.log a * w931005 ≤ k * t * (A * h * w079416 * Real.log a) +
      k * t * (M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt w802905))) / 2 := by
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w435752 : (0 : ℝ) < k * t := mul_pos (by linarith) ht
  have w423507 : (0 : ℝ) < Θ := by linarith
  have w479070 : ϖ ≤ Real.sqrt ϖ := w100844 w845218 w783453
  have w936555 : w802905 ≤ Real.sqrt w802905 := w100844 w064216 w362495
  have w033548 : η ≤ η ^ (1 / 4 : ℝ) := by
    have e := Real.rpow_le_rpow_of_exponent_ge w117014 w387727 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at e
  have w932457 : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg w117014.le _
  have w848621 := Real.sqrt_nonneg ϖ
  have hso := Real.sqrt_nonneg w802905
  set E := ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt w802905 with w903910
  have w076856 : 0 ≤ E := by rw [w903910]; linarith
  have w646646 : (0 : ℝ) ≤ M := by linarith
  have w631381 := Real.sqrt_nonneg M
  have w432643 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt w646646
  have w361488 : 0 ≤ (ε + 2 * ϖ + w802905) * Real.sqrt M := mul_nonneg (by linarith) w631381
  have w891875 : (1 : ℝ) ≤ Θ ^ cN := one_le_pow₀ w650868
  have w767888 : 0 ≤ (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt w802905)) * Real.sqrt M := by
    apply mul_nonneg _ w631381
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ Θ ^ cN)
      (by linarith : 0 ≤ Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt w802905)
    linarith
  have w307765 : 0 ≤ A * h * w079416 + 2 * h * η * M := by
    have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ A) w767044) w221372
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) w767044) w117014.le) w646646
    linarith
  have w080184 := w311264 hk ht.le w361488 w767888 w018422 w800715 w816854 w341115 hle w156420 w307765
  have w886785 : Real.sqrt S ≤ Θ * Real.sqrt M := by
    have e1 : Real.sqrt S ≤ Real.sqrt (Θ * M) :=
      Real.sqrt_le_sqrt (le_trans w898539 (mul_le_mul_of_nonneg_right w394628 w646646))
    rw [Real.sqrt_mul w423507.le] at e1
    exact le_trans e1 (mul_le_mul_of_nonneg_right (w696959 w650868) w631381)
  have w704217 : (ε + 2 * ϖ + w802905) * Real.sqrt M +
      (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt w802905)) * Real.sqrt M ≤
      3 * Θ ^ cN * Real.sqrt M * E := by
    have w674330 : Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt w802905) ≤ Θ ^ cN * E :=
      mul_le_mul_of_nonneg_left (by rw [w903910]; linarith) (by linarith)
    have w399631 := mul_le_mul_of_nonneg_right w891875 w076856
    have w514551 : ε + 2 * ϖ + w802905 + ε ≤ 2 * E := by rw [w903910]; linarith
    have w532452 : ε + 2 * ϖ + w802905 + (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt w802905)) ≤
        3 * Θ ^ cN * E := by linarith
    have w760360 := mul_le_mul_of_nonneg_right w532452 w631381
    linarith
  have w137434 : ((ε + 2 * ϖ + w802905) * Real.sqrt M) ^ 2 ≤ 8 * (E * M) := by
    have e : ((ε + 2 * ϖ + w802905) * Real.sqrt M) ^ 2 = (ε + 2 * ϖ + w802905) ^ 2 * M := by
      rw [mul_pow, Real.sq_sqrt w646646]
    rw [e]
    have i0 : 0 ≤ ε + 2 * ϖ + w802905 := by linarith
    have w674330 : ε + 2 * ϖ + w802905 ≤ 4 := by linarith
    have w399631 : ε + 2 * ϖ + w802905 ≤ 2 * E := by rw [w903910]; linarith
    have w514551 := mul_le_mul_of_nonneg_left w674330 i0
    have w532452 : (ε + 2 * ϖ + w802905) ^ 2 ≤ 8 * E := by linarith
    have w760360 := mul_le_mul_of_nonneg_right w532452 w646646
    linarith
  have hG : Real.sqrt S * ((ε + 2 * ϖ + w802905) * Real.sqrt M +
      (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt w802905)) * Real.sqrt M) +
      ((ε + 2 * ϖ + w802905) * Real.sqrt M) ^ 2 / 2 ≤ 7 * Θ ^ (cN + 1) * (M * E) := by
    have w674330 := mul_le_mul w886785 w704217 (add_nonneg w361488 w767888) (mul_nonneg w423507.le w631381)
    have e1 : Θ * Real.sqrt M * (3 * Θ ^ cN * Real.sqrt M * E) = 3 * Θ ^ (cN + 1) * (M * E) := by
      calc _ = 3 * (Θ ^ cN * Θ) * (Real.sqrt M * Real.sqrt M) * E := by ring
        _ = _ := by rw [w432643, ← pow_succ]; ring
    have w399631 := mul_le_mul_of_nonneg_right (one_le_pow₀ w650868 : (1 : ℝ) ≤ Θ ^ (cN + 1)) (mul_nonneg w646646 w076856)
    linarith
  have ha0 : (0 : ℝ) < a := by linarith
  have w300052 : 0 ≤ Real.log a := Real.log_nonneg w350689
  have w497122 : Real.log a ≤ 1 := by
    have e1 := Real.log_le_sub_one_of_pos ha0
    linarith
  generalize w779249 : Real.sqrt S * ((ε + 2 * ϖ + w802905) * Real.sqrt M +
      (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt w802905)) * Real.sqrt M) +
      ((ε + 2 * ϖ + w802905) * Real.sqrt M) ^ 2 / 2 = G at w080184 hG
  have w736210 : 0 ≤ G := by
    rw [← w779249]
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg S) (add_nonneg w361488 w767888)) (div_nonneg (sq_nonneg _) (by norm_num))
  have w758671 : 0 ≤ ((k : ℝ) * t) ^ 2 := sq_nonneg _
  have s1 := mul_le_mul_of_nonneg_left w080184 w300052
  have w856263 : 0 ≤ 2 * h * η * M := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) w767044) w117014.le) w646646
  have s2 : Real.log a * (k * t * (2 * h * η * M) + (k * t) ^ 2 * G) ≤
      k * t * (2 * h * η * M) + (k * t) ^ 2 * G :=
    mul_le_of_le_one_left (add_nonneg (mul_nonneg w435752.le w856263) (mul_nonneg w758671 w736210)) w497122
  have e1 : Real.log a * (k * t * (A * h * w079416 + 2 * h * η * M) + (k * t) ^ 2 * G) =
      k * t * (A * h * w079416 * Real.log a) + Real.log a * (k * t * (2 * h * η * M) + (k * t) ^ 2 * G) := by
    ring
  have w964860 : h * η ≤ h * E := mul_le_mul_of_nonneg_left (le_trans w033548 (by rw [w903910]; linarith)) w767044
  have w624511 : 16 * (2 * h * η * M) ≤ 2 * (k * t) * (E * M) := by
    have f1 := mul_le_mul_of_nonneg_right w964860 w646646
    have f2 := mul_le_mul_of_nonneg_right hhk (mul_nonneg w076856 w646646)
    linarith
  have w886459 := mul_le_mul_of_nonneg_left hG w758671
  have w407511 : 7 * Θ ^ (cN + 1) + 1 / 8 ≤ Θ ^ c / 2 := by
    have w694113 : (1 : ℝ) ≤ Θ ^ (cN + 1) := one_le_pow₀ w650868
    linarith
  have w215507 := mul_le_mul_of_nonneg_left w407511 (mul_nonneg w758671 (mul_nonneg w646646 w076856))
  have w550863 := mul_le_mul_of_nonneg_left w624511 w435752.le
  linarith

theorem w413692 {k : ℕ} (hk : 1 ≤ k) {w591178 : ℕ} {t h M Θ w o w480636 ε ϖ T V E : ℝ} (ht : 0 < t)
    (w767044 : 0 ≤ h) (hM1 : 1 ≤ M) (w650868 : 1 ≤ Θ) (w666504 : (k : ℝ) ≤ t) (hw0 : 0 ≤ w) (hV0 : 0 ≤ V) (w116903 : 0 ≤ o) (w522544 : 0 ≤ w480636)
    (w330382 : o + 3 * w480636 ≤ 4 * V) (w933533 : 20 / T ≤ 20 * V) (w128574 : ε + 9 * ϖ ≤ 9 * E) (w076856 : 0 ≤ E)
    (w390048 : k * Real.sqrt M * w ≤
      Real.sqrt (Θ ^ w591178) * M * (Real.sqrt (k * (k * t) * h * ϖ) + 2 * ((k * t + h) * V))) :
    k * Real.sqrt M * (t * (o + 3 * w480636) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M + w + 1) ≤
      Θ ^ w591178 * (M * (9 * (k * t * E) + 5 * t + Real.sqrt (k * (k * t) * h * ϖ) + 26 * ((k * t + h) * V))) := by
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w646646 : (0 : ℝ) ≤ M := by linarith
  have w631381 := Real.sqrt_nonneg M
  have w432643 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt w646646
  have w139706 : Real.sqrt M ≤ M := w696959 hM1
  have w094685 : (1 : ℝ) ≤ Θ ^ w591178 := one_le_pow₀ w650868
  have w435752 : (0 : ℝ) ≤ k * t := by positivity
  have w429459 : (k : ℝ) * t * V ≤ (k * t + h) * V := by
    have := mul_nonneg w767044 hV0
    have e : ((k : ℝ) * t + h) * V = k * t * V + h * V := by ring
    linarith
  have w184790 := mul_le_mul w139706 w330382 (by linarith) w646646
  have w674330 := mul_le_mul_of_nonneg_left w184790 w435752
  have w399631 := mul_le_mul w666504 w139706 w631381 ht.le
  have w514551 : (k : ℝ) * Real.sqrt M * (t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M) =
      k * t * M * (ε + 9 * ϖ + 20 / T) := by
    calc _ = k * t * (Real.sqrt M * Real.sqrt M) * (ε + 9 * ϖ + 20 / T) := by ring
      _ = _ := by rw [w432643]
  have w532452 : ε + 9 * ϖ + 20 / T ≤ 9 * E + 20 * V := by linarith
  have w760360 := mul_le_mul_of_nonneg_left w532452 (mul_nonneg w435752 w646646)
  have w852352 := mul_le_mul_of_nonneg_left w429459 w646646
  have e : (k : ℝ) * Real.sqrt M * (t * (o + 3 * w480636) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M + w + 1) =
      k * t * (Real.sqrt M * (o + 3 * w480636)) + 4 * (k * Real.sqrt M) +
        k * Real.sqrt M * (t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M) + k * Real.sqrt M * w + k * Real.sqrt M := by
    ring
  have hsq : Real.sqrt (Θ ^ w591178) ≤ Θ ^ w591178 := w696959 w094685
  have w054286 := Real.sqrt_nonneg ((k : ℝ) * (k * t) * h * ϖ)
  have w600529 : 0 ≤ ((k : ℝ) * t + h) * V := mul_nonneg (by positivity) hV0
  have hnn : 0 ≤ M * (Real.sqrt (k * (k * t) * h * ϖ) + 2 * ((k * t + h) * V)) :=
    mul_nonneg w646646 (by linarith)
  have w630743 := mul_le_mul_of_nonneg_right hsq hnn
  have w327918 : 0 ≤ M * (9 * (k * t * E) + 5 * t + 24 * ((k * t + h) * V)) :=
    mul_nonneg w646646 (by have := mul_nonneg w435752 w076856; linarith)
  have w367541 := mul_le_mul_of_nonneg_right w094685 w327918
  linarith

theorem w145616 {k : ℕ} (hk : 1 ≤ k) {c w591178 : ℕ} {t Θ M R₀ L Y err w374330 b w E w441309 w803503 : ℝ} (ht : 0 < t)
    (w423507 : 0 < Θ) (w646646 : 0 ≤ M) (hR₀ : 0 ≤ R₀) (w262360 : 0 ≤ L) (w597482 : 0 ≤ Y) (hw0 : 0 ≤ w)
    (he₁ : Real.sqrt err / w374330 ≤ w) (he₂ : err / (w374330 * b) ≤ w) (w457901 : b ≤ w + 1)
    (hτ : R₀ * k ^ 2 * L ≤ 414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t)
    (w146387 : k * Real.sqrt M * (Y + w + 1) ≤ Θ ^ w591178 * (M * (9 * (k * t * E) + 5 * t + w441309 + 26 * w803503)))
    (w076856 : 0 ≤ E) (w054286 : 0 ≤ w441309) (w600529 : 0 ≤ w803503) (w619423 : 10 ^ 8 * Θ ^ (w591178 + 3) ≤ Θ ^ c) :
    12 * R₀ * k ^ 2 * L * (2 * (Y + Real.sqrt err / w374330) + b) + 4 * R₀ * k ^ 2 * L * err / (w374330 * b) ≤
      k * t * (Θ ^ c * (M * (k * t * E / 2 + t / 2 + w441309 + w803503))) := by
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w435752 : (0 : ℝ) < k * t := mul_pos (by linarith) ht
  have w828501 := w862918 hR₀ w262360 w597482 hw0 he₁ he₂ w457901 hτ
  have w040442 : 4 * R₀ * k ^ 2 * L * err / (w374330 * b) = 4 * R₀ * k ^ 2 * L * (err / (w374330 * b)) := by ring
  have w538730 : 0 ≤ (k : ℝ) * t * E := mul_nonneg w435752.le w076856
  have w547309 : 0 ≤ M * (k * t * E / 2 + t / 2 + w441309 + w803503) := mul_nonneg w646646 (by linarith)
  have w081952 : 16560 * (M * (9 * (k * t * E) + 5 * t + w441309 + 26 * w803503)) ≤
      10 ^ 8 * (M * (k * t * E / 2 + t / 2 + w441309 + w803503)) := by
    have := mul_nonneg w646646 w538730
    have := mul_nonneg w646646 ht.le
    have := mul_nonneg w646646 w054286
    have := mul_nonneg w646646 w600529
    linarith
  have w376242 := mul_le_mul_of_nonneg_left w081952 (pow_nonneg w423507.le (w591178 + 3))
  have w853793 := mul_le_mul_of_nonneg_right w619423 w547309
  have w943554 := mul_le_mul_of_nonneg_left w146387
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16560) w435752.le) (pow_nonneg w423507.le 3))
  have eA : 40 * (414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t) * (Y + w + 1) =
      16560 * (k * t) * Θ ^ 3 * (k * Real.sqrt M * (Y + w + 1)) := by ring
  have eB : 16560 * ((k : ℝ) * t) * Θ ^ 3 * (Θ ^ w591178 * (M * (9 * (k * t * E) + 5 * t + w441309 + 26 * w803503))) =
      k * t * (Θ ^ (w591178 + 3) * (16560 * (M * (9 * (k * t * E) + 5 * t + w441309 + 26 * w803503)))) := by ring
  have w980992 := mul_le_mul_of_nonneg_left w376242 w435752.le
  have w042633 := mul_le_mul_of_nonneg_left w853793 w435752.le
  have w164545 : (k : ℝ) * t * (Θ ^ (w591178 + 3) * (10 ^ 8 * (M * (k * t * E / 2 + t / 2 + w441309 + w803503)))) =
      k * t * (10 ^ 8 * Θ ^ (w591178 + 3) * (M * (k * t * E / 2 + t / 2 + w441309 + w803503))) := by ring
  rw [w040442]
  linarith only [w828501, eA, w943554, eB, w980992, w164545, w042633]

end w920300.w502244.w767491.w056442
