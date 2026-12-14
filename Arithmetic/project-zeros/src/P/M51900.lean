module

public import P.M08298
public import P.M69051

@[expose] public section

noncomputable section

namespace w920300.v599355.w800853

set_option maxHeartbeats 800000 in
theorem w483221 (C₀ T h Θ Λ r M L R D o w007812 w366876 ch : ℝ) (hC₀ : 1 ≤ C₀) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (w671688 : Θ ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ≤ T) (w112154 : T ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ≤ h)
    (hΛ : (h * T) ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ≤ Λ) (w646872 : Real.log (h * T) ≤ Θ) (hr : 1 ≤ r)
    (hrM : r + 1 ≤ M) (w812362 : M ≤ Θ) (w831488 : 1 ≤ L) (w638520 : L ≤ Θ)
    (w569335 : 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) * (2 / 5 * h) ≤ w007812)
    (w424376 : w007812 ≤ 2 / 5 * h * Θ ^ (1000 * C₀)) (hD0 : 0 ≤ D) (hD1 : D ≤ h * T) (hR : 1 ≤ R) (w116903 : 0 ≤ o)
    (w122121 : o ≤ T ^ (-(6 / 10 : ℝ))) (w221587 : 0 ≤ w366876) (w563615 : w366876 ≤ R + o) (w983528 : 0 ≤ ch) (w199896 : ch ≤ (r + 1) ^ 2) :
    let S := (h * T) ^ 3
    let σ := Real.sqrt (M * L) + 1
    let w608293 := (r + 1) ^ 2 * (R + T⁻¹)
    let w927134 := ch * D + (r + 1) ^ 2 * T ^ 6 * Real.log S
    let w279498 := w608293 + 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) + r + 2
    let w090496 := w927134 + (r + 2) * T ^ 6 * Real.log S
    let w802353 := (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹
    let ν := Real.sqrt (r ^ 3) * w366876
    let ϖ := 2 / 5 * h
    let w532364 := 3 * (w007812 / ϖ) + C₀ * (w802353 + T⁻¹ + 1 / ϖ)
    let w775857 := 10 * w090496 + C₀ * (ϖ * (ν + w802353 + 1) ^ 2 + w007812 * Real.log (6 * w007812) / ϖ + T ^ 6 * Real.log S)
    (0 < h ∧ 100 ≤ S ∧ 10 ^ 9 ≤ T ∧ T ≤ S ∧ T ^ 8 ≤ S ∧ 1 / T ≤ T⁻¹ ∧ T⁻¹ ≤ 1 ∧ S ^ 140 ≤ Λ) ∧
    ((r + 1) ^ 2 * (R + 1) ≤ T ∧ (r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) ∧
    (r ≤ T ∧ 1 ≤ σ ∧ σ ≤ T ∧ M * L ≤ σ ^ 2 ∧ w279498 ≤ T ∧ w090496 ≤ S / 10 ^ 9) ∧
    (1 ≤ ϖ ∧ 0 ≤ w279498 ∧ 0 ≤ w802353 ∧ 0 ≤ w090496 ∧ ϖ * (4 * w279498 + 4 * w802353 + 2) + 4 ≤ w007812 ∧
      w007812 / ϖ + 4 * w279498 + 4 * w802353 + 10 ≤ T ∧
      C₀ * (10 * w090496 + ϖ * (ν + w802353 + 1) ^ 2 + w007812 * Real.log (6 * w007812) / ϖ + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) ∧
    ((10 * r)⁻¹ ≤ T ∧ w532364 ≤ T ∧ w775857 ≤ S / 10 ^ 9) ∧
    ((10 * r)⁻¹ * w532364 + T⁻¹ ≤ w007812 / ϖ + 2 ∧
      (10 * r)⁻¹ * w775857 + T ^ 6 * Real.log S ≤
        (10 * r)⁻¹ * (10 * ch * D + 1000 * C₀ * ϖ * r ^ 3 * (w366876 + 1) ^ 2) + T ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ∧
      (10 * r)⁻¹ * (C₀ * (w802353 + T⁻¹ + 1 / ϖ)) + T⁻¹ ≤ 1000 * C₀ * r ^ 2 * o + T ^ (-(9 / 10 : ℝ))) ∧
    ((10 * r)⁻¹ * (C₀ * (ν + w802353 + 1)) ≤ 1000 * C₀ * Real.sqrt r * (w366876 + 1) ∧
      M * L ≤ T ^ (1 / 1000 : ℝ) ∧ (10 * r)⁻¹ * (3 * (8 * r)) ≤ 100 ∧
      (10 * r)⁻¹ * (3 * (0 + 2 / ϖ)) ≤ 1000 * C₀ / T) := by
  obtain ⟨K, w243701⟩ : ∃ K : ℕ, K = ⌈1000 * C₀⌉₊ + 1 := ⟨_, rfl⟩
  rw [← w243701] at w671688 w112154 hΛ ⊢
  intro S σ w608293 w927134 w279498 w090496 w802353 ν ϖ w532364 w775857
  have hSd : S = (h * T) ^ 3 := rfl
  have w274796 : σ = Real.sqrt (M * L) + 1 := rfl
  have w560459 : w608293 = (r + 1) ^ 2 * (R + T⁻¹) := rfl
  have w121769 : w927134 = ch * D + (r + 1) ^ 2 * T ^ 6 * Real.log S := rfl
  have w388331 : w279498 = w608293 + 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) + r + 2 := rfl
  have w375812 : w090496 = w927134 + (r + 2) * T ^ 6 * Real.log S := rfl
  have w009674 : w802353 = (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹ := rfl
  have w713990 : ν = Real.sqrt (r ^ 3) * w366876 := rfl
  have w748304 : ϖ = 2 / 5 * h := rfl
  have w050101 : w532364 = 3 * (w007812 / ϖ) + C₀ * (w802353 + T⁻¹ + 1 / ϖ) := rfl
  have w364224 : w775857 = 10 * w090496 + C₀ * (ϖ * (ν + w802353 + 1) ^ 2 + w007812 * Real.log (6 * w007812) / ϖ +
      T ^ 6 * Real.log S) := rfl
  clear_value S σ w608293 w927134 w279498 w090496 w802353 ν ϖ w532364 w775857
  obtain ⟨Q, u, X, Y, hA, w305187, w789123, w328358, w404776, w389044, w333962, w763156, w372878, w791181, w637546, w515447, w261063, w783776,
      w331640, w131552, w675563, w671969, w273186, w380867, w411863, w958862, w583451, w643052, w744605, w164252, w948946, w537358, hW,
      w547309, w502886⟩ :=
    w698470.v075138 C₀ T h Θ Λ r M L R w007812 o S σ ϖ K D ch w366876 w608293 w927134 w279498 w090496 w802353 ν w243701 hC₀ hT hΘ w671688 w112154 hΛ w646872 hr hrM w812362 w831488 w638520 w569335 w424376 hR w122121 hSd w274796 w748304 hD0 hD1 w983528 w199896 w116903 w221587 w563615 w560459 w121769
      w388331 w375812 w009674 w713990
  unfold v000409.w503547 at hA
  obtain ⟨w308868, hud, w660390, w948063, hK, w650868, w404670, w857782, hr0, w819175, w155282, w596838, w307765, w146387, w742333, hQp,
      w227398, hQs, w337435, w539217, w767044, w420040, w846707, w038255, w845218, w617433, w428888, w783453, w187776, w683248, w522119,
      hu0, w659561, hu1, w070823, w523881, w391890, w994453, htu, w074567, w416263, w241102, w759327, w306346, w180663, w604852,
      w727036, w083527, w436804, w410059, hs0, w344415, hs1, w996282, hσ1, w901466, w940100, w605702, w153720, w654789, w740422,
      w944163, w367731, w483041, w478145, w552523, w582426, w655452, w640334, w091643, w346916, w159312, w917660, w482747, w373706,
      w186451, w984207, w726121, w450860, w347094, w533397, w222101, w557463, w240912, w091767, w597482, w840804, w933409, w658129,
      w722820, hS, w886819, hTS, w338485, w102513, w329873⟩ := hA
  have w886568 : 0 < (10 * r)⁻¹ := inv_pos.2 (by linarith)
  have w445336 : (10 * r)⁻¹ * r = 1 / 10 := by rw [mul_inv, inv_mul_cancel_right₀ hr0.ne']; norm_num
  have w637900 : (10 * r)⁻¹ ≤ 1 / 10 := by
    linarith [mul_le_mul_of_nonneg_left hr w886568.le]
  have w108524 : w532364 ≤ T := by
    rw [w050101]
    have a1 : C₀ * (w802353 + T⁻¹ + 1 / ϖ) ≤ Q * 3 := mul_le_mul w655452 (by linarith) (by linarith) w307765.le
    have a2 : 6 * Q ≤ Q ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) w307765.le
    have a3 := hQp 2 (by norm_num)
    linarith
  have w164865 : w775857 ≤ S / 10 ^ 9 := by
    rw [w364224]
    have a1 : 10 * w090496 ≤ C₀ * (10 * w090496) := le_mul_of_one_le_left (by linarith) hC₀
    linarith
  have w664630 : C₀ * (w802353 + T⁻¹ + 1 / ϖ) ≤ 1 := by
    have a1 : w802353 + T⁻¹ + 1 / ϖ ≤ 7 * Q ^ 2 * u⁻¹ := by
      have := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) w146387) w523881.le
      linarith
    have a2 : C₀ * (w802353 + T⁻¹ + 1 / ϖ) ≤ Q * (7 * Q ^ 2 * u⁻¹) :=
      mul_le_mul w655452 a1 (by linarith) w307765.le
    have a3 : 7 * Q ^ 3 * u⁻¹ ≤ Q ^ 4 * u⁻¹ :=
      mul_le_mul_of_nonneg_right (hQs 3 7 (by norm_num)) w523881.le
    have w560602 := w241102 4 (by norm_num)
    linarith
  have w378420 : (10 * r)⁻¹ * w532364 + T⁻¹ ≤ w007812 / ϖ + 2 := by
    rw [w050101]
    have a1 : (10 * r)⁻¹ * (3 * (w007812 / ϖ)) ≤ 1 * (w007812 / ϖ) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) w159312
    have a2 : (10 * r)⁻¹ * (C₀ * (w802353 + T⁻¹ + 1 / ϖ)) ≤ (10 * r)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left w664630 w886568.le
    linarith
  have w672593 : (10 * r)⁻¹ * w775857 + T ^ 6 * Real.log S ≤
      (10 * r)⁻¹ * (10 * ch * D + 1000 * C₀ * ϖ * r ^ 3 * (w366876 + 1) ^ 2) + T ^ (10000 * K) := by
    have w456038 : (ν + w802353 + 1) ^ 2 ≤ 1000 * r ^ 3 * (w366876 + 1) ^ 2 := by
      have a1 : ν + w802353 + 1 ≤ 2 * (r * Real.sqrt r) * (w366876 + 1) := by
        rw [w713990, w347094]
        linarith [mul_le_mul_of_nonneg_right w533397 (by linarith : (0 : ℝ) ≤ w366876 + 1)]
      have a2 : (ν + w802353 + 1) ^ 2 ≤ (2 * (r * Real.sqrt r) * (w366876 + 1)) ^ 2 :=
        pow_le_pow_left₀ w948946 a1 2
      have a3 : (2 * (r * Real.sqrt r) * (w366876 + 1)) ^ 2 = 4 * r ^ 3 * (w366876 + 1) ^ 2 := by
        rw [show (2 * (r * Real.sqrt r) * (w366876 + 1)) ^ 2 = 4 * (r * Real.sqrt r) ^ 2 * (w366876 + 1) ^ 2 by ring,
          w557463]
      have w560602 : 0 ≤ r ^ 3 * (w366876 + 1) ^ 2 := mul_nonneg (pow_pos hr0 3).le (sq_nonneg _)
      linarith
    have k1' : C₀ * (ϖ * (ν + w802353 + 1) ^ 2) ≤ 1000 * C₀ * ϖ * r ^ 3 * (w366876 + 1) ^ 2 := by
      have := mul_le_mul_of_nonneg_left w456038 (mul_nonneg w819175 w845218.le)
      linarith
    obtain ⟨V, w165578⟩ : ∃ V : ℝ, V = 10 * (((r + 1) ^ 2 + (r + 2)) * (T ^ 6 * Real.log S)) +
        C₀ * (w007812 * Real.log (6 * w007812) / ϖ + T ^ 6 * Real.log S) := ⟨_, rfl⟩
    have w475049 : 0 ≤ V := by
      rw [w165578]
      have := mul_nonneg (add_nonneg (sq_nonneg (r + 1)) (by linarith : (0 : ℝ) ≤ r + 2)) w389044
      have := mul_nonneg w819175 (add_nonneg w186451 w389044)
      linarith
    have w303567 : V + T ^ 6 * Real.log S ≤ T ^ (10000 * K) := by
      rw [w165578]
      have w747348 : T ^ 6 * Real.log S ≤ 3 * Q * T ^ 6 := by
        linarith [mul_le_mul_of_nonneg_left w083527 w240912.le]
      have w277002 : (r + 1) ^ 2 + (r + 2) ≤ 2 * Q ^ 2 := by
        linarith [le_self_pow₀ w146387 (by norm_num : 2 ≠ 0)]
      have w583709 : ((r + 1) ^ 2 + (r + 2)) * (T ^ 6 * Real.log S) ≤ (2 * Q ^ 2) * (3 * Q * T ^ 6) :=
        mul_le_mul w277002 w747348 w389044 (by positivity)
      have w810668 : C₀ * (w007812 * Real.log (6 * w007812) / ϖ + T ^ 6 * Real.log S) ≤
          Q * (3 * Q ^ 2 + 3 * Q * T ^ 6) :=
        mul_le_mul w655452 (by linarith) (add_nonneg w186451 w389044) w307765.le
      have w623347 : Q ^ 3 ≤ Q ^ 3 * T ^ 6 := le_mul_of_one_le_right (pow_pos w307765 3).le w091767
      have w355749 : Q * T ^ 6 ≤ Q ^ 3 * T ^ 6 :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ w146387 (by norm_num)) w240912.le
      have w331617 : Q ^ 2 * T ^ 6 ≤ Q ^ 3 * T ^ 6 :=
        mul_le_mul_of_nonneg_right (w227398 2 3 (by norm_num)) w240912.le
      have w709898 : 70 * Q ^ 3 * T ^ 6 ≤ Q ^ 4 * T ^ 6 :=
        mul_le_mul_of_nonneg_right (hQs 3 70 (by norm_num)) w240912.le
      have w069654 : Q ^ 4 * T ^ 6 ≤ T * T ^ 6 := mul_le_mul_of_nonneg_right (hQp 4 (by norm_num)) w240912.le
      have w302917 : 0 ≤ Q ^ 3 * T ^ 6 := (mul_pos (pow_pos w307765 3) w240912).le
      have w976532 : T * T ^ 6 ≤ T ^ (10000 * K) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ w857782 (by omega)
      linarith
    have split : w775857 = 10 * (ch * D) + V + C₀ * (ϖ * (ν + w802353 + 1) ^ 2) := by
      rw [w364224, w375812, w121769, w165578]; ring
    rw [split]
    have m1 := mul_le_mul_of_nonneg_left k1' w886568.le
    have w066881 : (10 * r)⁻¹ * V ≤ V := mul_le_of_le_one_left w475049 (by linarith)
    linarith
  have w218016 : (10 * r)⁻¹ * (C₀ * (w802353 + T⁻¹ + 1 / ϖ)) + T⁻¹ ≤
      1000 * C₀ * r ^ 2 * o + T ^ (-(9 / 10 : ℝ)) := by
    rw [w416263, w009674]
    have p1 : (r + 1) ^ 2 ≤ 4 * r ^ 2 := by
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * r + 1) (by linarith : (0 : ℝ) ≤ r - 1)]
    have w295352 : (10 * r)⁻¹ * r ^ 2 = r / 10 := by rw [sq, ← mul_assoc, w445336]; ring
    have c1 : (10 * r)⁻¹ * (r + 1) ^ 2 ≤ 1000 * r ^ 2 := by
      have := mul_le_mul_of_nonneg_left p1 w886568.le
      linarith
    have c2 := mul_le_mul_of_nonneg_right c1 (mul_nonneg w819175 w116903)
    obtain ⟨G, w779249⟩ : ∃ G : ℝ, G = (r + 1) ^ 2 * T⁻¹ + (2 * r + r + 3) * T⁻¹ + T⁻¹ + 1 / ϖ :=
      ⟨_, rfl⟩
    have w791832 : 0 ≤ G := by
      rw [w779249]
      have := mul_nonneg (sq_nonneg (r + 1)) w846707.le
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * r + r + 3) w846707.le
      linarith
    have w915672 : C₀ * G ≤ Q * (2 * Q ^ 2 * T⁻¹) := by
      refine mul_le_mul w655452 ?_ w791832 w307765.le
      rw [w779249]
      have d1 := mul_le_mul_of_nonneg_right w328358 w846707.le
      have d2 := mul_le_mul_of_nonneg_right (by linarith : 2 * r + r + 3 ≤ 3 * Q) w846707.le
      have d3 : 3 * Q + 2 ≤ Q ^ 2 := by
        rw [sq]; linarith [mul_le_mul_of_nonneg_right (by linarith : (5 : ℝ) ≤ Q) w307765.le]
      have w485701 := mul_le_mul_of_nonneg_right d3 w846707.le
      linarith
    have w905775 : (10 * r)⁻¹ * (C₀ * G) ≤ C₀ * G :=
      mul_le_of_le_one_left (mul_nonneg w819175 w791832) (by linarith)
    have w383179 : (2 * Q ^ 3 + 1) * T⁻¹ ≤ u * T⁻¹ := by
      refine mul_le_mul_of_nonneg_right ?_ w846707.le
      have e1 : 3 * Q ^ 3 ≤ Q ^ 4 := hQs 3 3 (by norm_num)
      have e2 : Q ^ 4 ≤ Q ^ 1000 := w227398 4 1000 (by norm_num)
      have w694113 : 1 ≤ Q ^ 3 := one_le_pow₀ w146387
      linarith
    have split : C₀ * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹ + T⁻¹ + 1 / ϖ) =
        C₀ * (r + 1) ^ 2 * o + C₀ * G := by
      rw [w779249]; ring
    rw [split]
    linarith
  have w800141 : (10 * r)⁻¹ * (C₀ * (ν + w802353 + 1)) ≤ 1000 * C₀ * Real.sqrt r * (w366876 + 1) := by
    have w194925 : (10 * r)⁻¹ * ν = Real.sqrt r * w366876 / 10 := by
      rw [w713990, w347094]
      calc (10 * r)⁻¹ * (r * Real.sqrt r * w366876) = ((10 * r)⁻¹ * r) * Real.sqrt r * w366876 := by ring
        _ = Real.sqrt r * w366876 / 10 := by rw [w445336]; ring
    have a1 : (10 * r)⁻¹ * (w802353 + 1) ≤ (10 * r)⁻¹ * 2 := mul_le_mul_of_nonneg_left (by linarith) w886568.le
    have a2 : 0 ≤ Real.sqrt r * w366876 := mul_nonneg w984207 w221587
    have a3 : (10 * r)⁻¹ * (ν + w802353 + 1) ≤ 1000 * Real.sqrt r * (w366876 + 1) := by linarith
    have := mul_le_mul_of_nonneg_left a3 w819175
    linarith
  have w158106 : M * L ≤ T ^ (1 / 1000 : ℝ) := by
    have hw0 : 0 < T ^ (1 / 1000 : ℝ) := Real.rpow_pos_of_pos w404670 _
    have hw : (T ^ (1 / 1000 : ℝ)) ^ 1000 = T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num
    have w662433 : Q ^ 10 ≤ T ^ (1 / 1000 : ℝ) := by
      refine le_of_pow_le_pow_left₀ (n := 1000) (by norm_num) hw0.le ?_
      rw [hw, ← pow_mul]; exact hQp _ (by norm_num)
    have := le_self_pow₀ w146387 (by norm_num : 10 ≠ 0)
    linarith
  have w689633 : (10 * r)⁻¹ * (3 * (8 * r)) ≤ 100 := by linarith
  have w181012 : (10 * r)⁻¹ * (3 * (0 + 2 / ϖ)) ≤ 1000 * C₀ / T := by
    have a1 : 1000 * C₀ / T = 1000 * C₀ * T⁻¹ := div_eq_mul_inv _ _
    have a2 : (2 : ℝ) / ϖ = 2 * (1 / ϖ) := by ring
    have a3 : (10 * r)⁻¹ * (1 / ϖ) ≤ 1 / 10 * T⁻¹ := mul_le_mul w637900 w683248 w187776.le (by norm_num)
    have w560602 : T⁻¹ ≤ C₀ * T⁻¹ := le_mul_of_one_le_left w846707.le hC₀
    rw [a1, a2]
    linarith
  refine ⟨⟨w767044, by linarith, w102513, hTS, w338485, (one_div T).le, w038255, w329873⟩, ⟨w333962, w763156⟩,
    ⟨by linarith, hσ1, w940100, by rw [w274796]; linarith [w344415, hs0], w783776.trans (hQp 4 (by norm_num)), w675563⟩,
    ⟨w783453, w261063, w671969, w331640, w411863, w958862, w502886⟩, ⟨by linarith, w108524, w164865⟩, ⟨w378420, w672593, w218016⟩,
    ⟨w800141, w158106, w689633, w181012⟩⟩

end w920300.v599355.w800853
