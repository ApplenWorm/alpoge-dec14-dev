module

public import P.M45367

@[expose] public section

noncomputable section

namespace w920300.v599355.w800853.w698470

set_option maxHeartbeats 800000 in
theorem v075138 (C₀ T h Θ Λ r M L R w007812 o S σ ϖ : ℝ) (K : ℕ) (D ch w366876 w608293 w927134 w279498 w090496 w802353 ν : ℝ) (w243701 : K = ⌈1000 * C₀⌉₊ + 1) (hC₀ : 1 ≤ C₀) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (w671688 : Θ ^ (10000 * K) ≤ T) (w112154 : T ^ (10000 * K) ≤ h) (hΛ : (h * T) ^ (10000 * K) ≤ Λ)
    (w646872 : Real.log (h * T) ≤ Θ) (hr : 1 ≤ r) (hrM : r + 1 ≤ M) (w812362 : M ≤ Θ) (w831488 : 1 ≤ L) (w638520 : L ≤ Θ)
    (w569335 : 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) * (2 / 5 * h) ≤ w007812)
    (w424376 : w007812 ≤ 2 / 5 * h * Θ ^ (1000 * C₀)) (hR : 1 ≤ R) (w122121 : o ≤ T ^ (-(6 / 10 : ℝ)))
    (hSd : S = (h * T) ^ 3) (w274796 : σ = Real.sqrt (M * L) + 1) (w748304 : ϖ = 2 / 5 * h)
    (hD0 : 0 ≤ D) (hD1 : D ≤ h * T) (w983528 : 0 ≤ ch) (w199896 : ch ≤ (r + 1) ^ 2) (w116903 : 0 ≤ o) (w221587 : 0 ≤ w366876)
    (w563615 : w366876 ≤ R + o) (w560459 : w608293 = (r + 1) ^ 2 * (R + T⁻¹))
    (w121769 : w927134 = ch * D + (r + 1) ^ 2 * T ^ 6 * Real.log S)
    (w388331 : w279498 = w608293 + 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) + r + 2)
    (w375812 : w090496 = w927134 + (r + 2) * T ^ 6 * Real.log S)
    (w009674 : w802353 = (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) (w713990 : ν = Real.sqrt (r ^ 3) * w366876) :
    ∃ Q u X Y : ℝ, v000409.w503547 C₀ T h Θ Λ r M L R w007812 o S σ ϖ K Q u X Y ∧
      (r + 1 ≤ Q) ∧ (r + 2 ≤ Q) ∧ ((r + 1) ^ 2 ≤ Q ^ 2) ∧ (T ^ 6 * Real.log S ≤ 3 * Q * Y) ∧
      (0 ≤ T ^ 6 * Real.log S) ∧ ((r + 1) ^ 2 * (R + 1) ≤ T) ∧
      ((r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) ∧ (0 ≤ w608293) ∧
      (0 ≤ 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹))) ∧
      (20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤ 20 * Q ^ 3) ∧ (w608293 ≤ 2 * Q ^ 3) ∧ (0 ≤ w279498) ∧
      (w279498 ≤ Q ^ 4) ∧ (0 ≤ w090496) ∧ (w090496 ≤ Q ^ 4 * Y) ∧ (w090496 ≤ S / 10 ^ 9) ∧ (0 ≤ w802353) ∧
      (w802353 ≤ 5 * Q ^ 2 * u⁻¹) ∧ (w802353 ≤ 1) ∧ (ϖ * (4 * w279498 + 4 * w802353 + 2) + 4 ≤ w007812) ∧
      (w007812 / ϖ + 4 * w279498 + 4 * w802353 + 10 ≤ T) ∧ (0 ≤ ν) ∧ (w366876 ≤ 2 * Q) ∧ (ν ≤ 2 * Q ^ 3) ∧
      (ν + w802353 + 1 ≤ 3 * Q ^ 3) ∧ (0 ≤ ν + w802353 + 1) ∧ (ϖ * (ν + w802353 + 1) ^ 2 ≤ 9 * Q ^ 6 * Y) ∧
      (10 * w090496 + ϖ * (ν + w802353 + 1) ^ 2 + w007812 * Real.log (6 * w007812) / ϖ + T ^ 6 * Real.log S ≤ Q ^ 7 * Y) ∧
      (0 ≤ 10 * w090496 + ϖ * (ν + w802353 + 1) ^ 2 + w007812 * Real.log (6 * w007812) / ϖ + T ^ 6 * Real.log S) ∧
      (C₀ * (10 * w090496 + ϖ * (ν + w802353 + 1) ^ 2 + w007812 * Real.log (6 * w007812) / ϖ + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) := by
  obtain ⟨Q, u, X, Y, hA⟩ := v000409.v075138 C₀ T h Θ Λ r M L R w007812 o S σ ϖ K w243701 hC₀ hT hΘ w671688 w112154 hΛ w646872 hr hrM w812362 w831488 w638520 w569335 w424376 hR w122121 hSd w274796 w748304
  refine ⟨Q, u, X, Y, hA, ?_⟩
  unfold v000409.w503547 at hA
  obtain ⟨w308868, hud, w660390, w948063, hK, w650868, w404670, w857782, hr0, w819175, w155282, w596838, w307765, w146387, w742333, hQp,
      w227398, hQs, w337435, w539217, w767044, w420040, w846707, w038255, w845218, w617433, w428888, w783453, w187776, w683248, w522119,
      hu0, w659561, hu1, w070823, w523881, w391890, w994453, htu, w074567, w416263, w241102, w759327, w306346, w180663, w604852,
      w727036, w083527, w436804, w410059, hs0, w344415, hs1, w996282, hσ1, w901466, w940100, w605702, w153720, w654789, w740422,
      w944163, w367731, w483041, w478145, w552523, w582426, w655452, w640334, w091643, w346916, w159312, w917660, w482747, w373706,
      w186451, w984207, w726121, w450860, w347094, w533397, w222101, w557463, w240912, w091767, w597482, w840804, w933409, w658129,
      w722820, hS, w886819, hTS, w338485, w102513, w329873⟩ := hA
  have w305187 : r + 1 ≤ Q := by linarith
  have w789123 : r + 2 ≤ Q := by linarith
  have w328358 : (r + 1) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by linarith) w305187 2
  have w404776 : T ^ 6 * Real.log S ≤ 3 * Q * Y := by
    linarith [mul_le_mul_of_nonneg_left w083527 w240912.le,
      mul_le_mul_of_nonneg_left w933409 (by linarith : (0 : ℝ) ≤ 3 * Q)]
  have w389044 : 0 ≤ T ^ 6 * Real.log S := mul_nonneg w240912.le w727036
  have w333962 : (r + 1) ^ 2 * (R + 1) ≤ T := by
    calc (r + 1) ^ 2 * (R + 1) ≤ Q ^ 2 * (2 * Q) :=
          mul_le_mul w328358 (by linarith) (by linarith) (sq_nonneg Q)
      _ = 2 * Q ^ 3 := by ring
      _ ≤ Q ^ 4 := hQs 3 2 (by norm_num)
      _ ≤ T := hQp 4 (by norm_num)
  have w763156 : (r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by
    have e1 : D + T ^ 6 * Real.log S ≤ 4 * Q * Y := by
      linarith [mul_le_mul_of_nonneg_right w146387 w597482]
    calc (r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ Q ^ 2 * (4 * Q * Y) :=
          mul_le_mul w328358 e1 (add_nonneg hD0 w389044) (sq_nonneg Q)
      _ = 4 * Q ^ 3 * Y := by ring
      _ ≤ Q ^ 11 * Y :=
          mul_le_mul_of_nonneg_right ((hQs 3 4 (by norm_num)).trans (w227398 4 11 (by norm_num))) w597482
      _ ≤ S / 10 ^ 9 := w886819
  have w372878 : 0 ≤ w608293 := by rw [w560459]; exact mul_nonneg (sq_nonneg _) (by linarith)
  have w791181 : 0 ≤ 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have w637546 : 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤ 20 * Q ^ 3 := by
    have a1 : (r + 1) * σ ≤ Q * Q := mul_le_mul w305187 w901466 (by linarith) w307765.le
    have a2 : (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤ Q * Q * Q :=
      mul_le_mul a1 w944163 (by linarith) (mul_pos w307765 w307765).le
    linarith
  have w515447 : w608293 ≤ 2 * Q ^ 3 := by
    rw [w560459]
    calc (r + 1) ^ 2 * (R + T⁻¹) ≤ Q ^ 2 * (2 * Q) :=
          mul_le_mul w328358 (by linarith) (by linarith) (sq_nonneg Q)
      _ = 2 * Q ^ 3 := by ring
  have w261063 : 0 ≤ w279498 := by rw [w388331]; linarith
  have w783776 : w279498 ≤ Q ^ 4 := by
    rw [w388331]
    have w747348 : 23 * Q ^ 3 ≤ Q ^ 4 := hQs 3 23 (by norm_num)
    have w583709 : Q ≤ Q ^ 3 := le_self_pow₀ w146387 (by norm_num)
    linarith
  have w331640 : 0 ≤ w090496 := by
    rw [w375812, w121769]
    have := mul_nonneg w983528 hD0
    have := mul_nonneg (sq_nonneg (r + 1)) w389044
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ r + 2) w389044
    linarith
  have w131552 : w090496 ≤ Q ^ 4 * Y := by
    rw [w375812, w121769]
    have d1 : ch * D ≤ Q ^ 2 * Y := mul_le_mul (w199896.trans w328358) (hD1.trans w840804) hD0 (sq_nonneg Q)
    have d2 : (r + 1) ^ 2 * (T ^ 6 * Real.log S) ≤ Q ^ 2 * (3 * Q * Y) :=
      mul_le_mul w328358 w404776 w389044 (sq_nonneg Q)
    have d3 : (r + 2) * (T ^ 6 * Real.log S) ≤ Q * (3 * Q * Y) := mul_le_mul w789123 w404776 w389044 w307765.le
    have w485701 : Q ^ 2 * Y ≤ Q ^ 3 * Y := mul_le_mul_of_nonneg_right (w227398 2 3 (by norm_num)) w597482
    have w531433 : 7 * Q ^ 3 * Y ≤ Q ^ 4 * Y := mul_le_mul_of_nonneg_right (hQs 3 7 (by norm_num)) w597482
    linarith
  have w675563 : w090496 ≤ S / 10 ^ 9 :=
    calc w090496 ≤ Q ^ 4 * Y := w131552
      _ ≤ Q ^ 11 * Y := mul_le_mul_of_nonneg_right (w227398 4 11 (by norm_num)) w597482
      _ ≤ S / 10 ^ 9 := w886819
  have w671969 : 0 ≤ w802353 := by
    rw [w009674]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (mul_nonneg (by linarith) w846707.le)
  have w273186 : w802353 ≤ 5 * Q ^ 2 * u⁻¹ := by
    rw [w009674]
    have w802905 : (r + 1) ^ 2 * (o + T⁻¹) ≤ Q ^ 2 * (2 * u⁻¹) :=
      mul_le_mul w328358 (by linarith) (by linarith) (sq_nonneg Q)
    have w538570 : (2 * r + r + 3) * T⁻¹ ≤ (3 * Q) * u⁻¹ := mul_le_mul (by linarith) htu w846707.le (by linarith)
    have w179563 : Q * u⁻¹ ≤ Q ^ 2 * u⁻¹ := mul_le_mul_of_nonneg_right (le_self_pow₀ w146387 (by norm_num)) w523881.le
    linarith
  have w380867 : w802353 ≤ 1 := by
    have := w241102 3 (by norm_num)
    have h5 : 5 * Q ^ 2 * u⁻¹ ≤ Q ^ 3 * u⁻¹ := mul_le_mul_of_nonneg_right (hQs 2 5 (by norm_num)) w523881.le
    linarith
  have w411863 : ϖ * (4 * w279498 + 4 * w802353 + 2) + 4 ≤ w007812 := by
    have p1 : (r + 1) ^ 2 ≤ 4 * r ^ 2 := by
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * r + 1) (by linarith : (0 : ℝ) ≤ r - 1)]
    have p2 : w608293 ≤ 4 * r ^ 2 * (R + 1) := by
      rw [w560459]; exact mul_le_mul p1 (by linarith) (by linarith) (by positivity)
    have w042049 : (r + 1) * σ ≤ (2 * r) * (2 * Real.sqrt (M * L)) :=
      mul_le_mul (by linarith) (by rw [w274796]; linarith) (by linarith) (by linarith)
    have w182631 : (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤
        (2 * r) * (2 * Real.sqrt (M * L)) * (3 * Real.log T) :=
      mul_le_mul w042049 (by rw [w605702]; linarith) (by linarith) (mul_nonneg (by linarith) (by linarith))
    have w682313 : r * (Real.sqrt (M * L) * Real.log T) ≤ r ^ 2 * (Real.sqrt (M * L) * Real.log T) :=
      mul_le_mul_of_nonneg_right w483041 w478145
    have w734003 : r ^ 2 ≤ r ^ 2 * R := le_mul_of_one_le_right (by positivity) hR
    have w868376 : 1000 * (r ^ 2 * (R + Real.sqrt (M * L) * Real.log T)) ≤ X := by
      rw [w660390]
      linarith [mul_le_mul_of_nonneg_right hC₀ (mul_nonneg (by positivity : (0 : ℝ) ≤ r ^ 2)
        (by linarith : (0 : ℝ) ≤ R + Real.sqrt (M * L) * Real.log T))]
    have w268965 : 0 ≤ r ^ 2 * (Real.sqrt (M * L) * Real.log T) := mul_nonneg (sq_nonneg r) w478145
    have q : 4 * w279498 + 4 * w802353 + 2 + 4 * (1 / ϖ) ≤ X := by
      rw [w388331]; linarith
    have := mul_le_mul_of_nonneg_left q w845218.le
    linarith
  have w958862 : w007812 / ϖ + 4 * w279498 + 4 * w802353 + 10 ≤ T := by
    have a1 : Q ≤ Q ^ 4 := le_self_pow₀ w146387 (by norm_num)
    have a2 : 6 * Q ^ 4 ≤ Q ^ 5 := hQs 4 6 (by norm_num)
    have a3 := hQp 5 (by norm_num)
    linarith
  have w583451 : 0 ≤ ν := by rw [w713990]; exact mul_nonneg (Real.sqrt_nonneg _) w221587
  have w643052 : w366876 ≤ 2 * Q := by linarith
  have w744605 : ν ≤ 2 * Q ^ 3 := by
    rw [w713990, w347094]
    calc r * Real.sqrt r * w366876 ≤ Q ^ 2 * (2 * Q) := mul_le_mul w222101 w643052 w221587 (sq_nonneg Q)
      _ = 2 * Q ^ 3 := by ring
  have w164252 : ν + w802353 + 1 ≤ 3 * Q ^ 3 := by
    have := le_self_pow₀ w146387 (by norm_num : 3 ≠ 0); linarith
  have w948946 : 0 ≤ ν + w802353 + 1 := by linarith
  have w537358 : ϖ * (ν + w802353 + 1) ^ 2 ≤ 9 * Q ^ 6 * Y := by
    have a1 : (ν + w802353 + 1) ^ 2 ≤ (3 * Q ^ 3) ^ 2 := pow_le_pow_left₀ w948946 w164252 2
    have a2 : ϖ * (ν + w802353 + 1) ^ 2 ≤ Y * (3 * Q ^ 3) ^ 2 :=
      mul_le_mul (w617433.trans w658129) a1 (sq_nonneg _) w597482
    linarith
  have hW : 10 * w090496 + ϖ * (ν + w802353 + 1) ^ 2 + w007812 * Real.log (6 * w007812) / ϖ + T ^ 6 * Real.log S ≤
      Q ^ 7 * Y := by
    have a1 : Q ^ 4 * Y ≤ Q ^ 6 * Y := mul_le_mul_of_nonneg_right (w227398 4 6 (by norm_num)) w597482
    have a2 : Q ^ 2 * Y ≤ Q ^ 6 * Y := mul_le_mul_of_nonneg_right (w227398 2 6 (by norm_num)) w597482
    have a3 : Q * Y ≤ Q ^ 6 * Y := mul_le_mul_of_nonneg_right (le_self_pow₀ w146387 (by norm_num)) w597482
    have w560602 : 25 * Q ^ 6 * Y ≤ Q ^ 7 * Y := mul_le_mul_of_nonneg_right (hQs 6 25 (by norm_num)) w597482
    have w531508 : Q ^ 2 ≤ Q ^ 2 * Y := le_mul_of_one_le_right (sq_nonneg Q) w722820
    linarith
  have w547309 : 0 ≤ 10 * w090496 + ϖ * (ν + w802353 + 1) ^ 2 + w007812 * Real.log (6 * w007812) / ϖ + T ^ 6 * Real.log S := by
    have := mul_nonneg w845218.le (sq_nonneg (ν + w802353 + 1)); linarith
  have w502886 : C₀ * (10 * w090496 + ϖ * (ν + w802353 + 1) ^ 2 + w007812 * Real.log (6 * w007812) / ϖ +
      T ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by
    calc _ ≤ Q * (Q ^ 7 * Y) := mul_le_mul w655452 hW w547309 w307765.le
      _ = Q ^ 8 * Y := by ring
      _ ≤ Q ^ 11 * Y := mul_le_mul_of_nonneg_right (w227398 8 11 (by norm_num)) w597482
      _ ≤ S / 10 ^ 9 := w886819
  exact ⟨w305187, w789123, w328358, w404776, w389044, w333962, w763156, w372878, w791181, w637546, w515447, w261063, w783776,
    w331640, w131552, w675563, w671969, w273186, w380867, w411863, w958862, w583451, w643052, w744605, w164252, w948946, w537358, hW,
    w547309, w502886⟩

end w920300.v599355.w800853.w698470
