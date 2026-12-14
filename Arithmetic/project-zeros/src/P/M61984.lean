module

public import P.M91130
public import P.M84754
public import P.M35879
public import P.M19922
public import P.M91638
public import P.M36145
public import P.M10060
public import P.M01410

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.Filter w920300.v193216

set_option maxHeartbeats 800000 in
theorem v319926 (hH : w883580.w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∀ w779472 cs : ℕ, ∃ C : ℕ, ∀ w954241 : ℕ, ∃ c : ℕ, ∀ (B x : ℝ) (w : w883580.w178017) (sc : w816080)
    (h η ε Θ : ℝ) (m κ kl w202795 N R : ℕ) [NeZero N], ∀ hS : w437033 ce C c B x sc h η ε Θ m κ kl w202795 N R,
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), w604850 w779472 𝓔 N → (R : ℝ) ≤ w964453 h * Θ ^ w954241 →
      v542217 (w204465 (w := w) 𝓔 N (w964453 h) R) (Θ ^ (w954241 + C))
        (C * w964453 h * m ^ 2 * (κ * (m + 1) * (Real.log N + C * m + C * Real.log (κ * m))) + sc.T ^ c)
        (sc.T ^ (-(49 / 50 : ℝ))) := by
  obtain ⟨w201609, w166347, hf⟩ := w767634.w714962
  obtain ⟨w854751, w488229, hu⟩ := v599355.w185480.w820102
  refine ⟨0, fun ce _ w779472 _ => ⟨⌈w201609⌉₊ + 18 * ⌈w854751⌉₊ + w779472 + 20, fun w954241 => ⟨w954241 + 1300, ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl w202795 N R _ hS 𝓔 w608516 hR
  have w784561 : ((⌈w201609⌉₊ + 18 * ⌈w854751⌉₊ + w779472 + 20 : ℕ) : ℝ) = (⌈w201609⌉₊ : ℝ) + 18 * (⌈w854751⌉₊ : ℝ) + w779472 + 20 := by
    push_cast; ring
  have w868192 : w201609 ≤ (⌈w201609⌉₊ : ℝ) := Nat.le_ceil w201609
  have w325805 : w854751 ≤ (⌈w854751⌉₊ : ℝ) := Nat.le_ceil w854751
  have hn1 : (0 : ℝ) ≤ (⌈w201609⌉₊ : ℝ) := Nat.cast_nonneg _
  have hn2 : (0 : ℝ) ≤ (⌈w854751⌉₊ : ℝ) := Nat.cast_nonneg _
  have hn3 : (0 : ℝ) ≤ (w779472 : ℝ) := Nat.cast_nonneg _
  have w641282 := hS.w589959
  rw [w784561] at w641282
  have w283172 : w201609 ≤ Θ := by linarith
  have w914923 : 18 * w854751 ≤ Θ := by linarith
  have w052934 : (w779472 : ℝ) + 2 ≤ Θ := by linarith
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hS.w076532
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w423507 : (0 : ℝ) < Θ := by linarith
  have w116539 : ∀ k : ℕ, k ≤ w954241 + 1300 → Θ ^ k ≤ sc.T := fun k hk =>
    (pow_le_pow_right₀ w650868 hk).trans hS.w817031
  have w630199 : ∀ k : ℕ, k ≤ w954241 + 1300 → sc.T ^ k ≤ sc.T ^ (w954241 + 1300) := fun k hk =>
    pow_le_pow_right₀ w857782 hk
  have w112154 : sc.T ≤ h := (show sc.T ≤ sc.T ^ (w954241 + 1300) by simpa using w630199 1 (by omega)).trans hS.w370779.w712866
  have w420040 : (1 : ℝ) ≤ h := by linarith
  have w767044 : (0 : ℝ) < h := by linarith
  have w306346 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w420040 w857782
  have w311977 : Real.log (h * sc.T) ≤ Θ := hS.w198321
  have w461334 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg w306346
  have w180663 : Real.log sc.T ≤ Θ := le_trans (Real.log_le_log w404670 (le_mul_of_one_le_left w404670.le w420040)) w311977
  have w662980 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w671688 : Θ ≤ sc.T := by simpa using w116539 1 (by omega)
  have w155282 : Θ ^ 2 ≤ sc.T := w116539 2 (by omega)
  have w134156 : Θ ^ 3 ≤ sc.T := w116539 3 (by omega)
  have w587463 : 5 + Θ ≤ sc.T := by
    have a : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ w423507.le
    linarith [show Θ ^ 2 = Θ * Θ from sq Θ]
  have w212805 : Θ ^ 5 ≤ sc.T := w116539 5 (by omega)
  have w957931 : (10 : ℝ) ^ 10 ≤ sc.T := by
    have : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
    norm_num at this ⊢; linarith
  have hϖ : (w964453 h : ℝ) = 2 / 5 * h := by
    rw [w964453, Real.coe_toNNReal _ (by positivity)]
  have w783453 : (1 : ℝ≥0) ≤ w964453 h := by
    rw [← NNReal.coe_le_coe, hϖ]; push_cast; linarith
  have w521307 : (1 : ℝ) ≤ w964453 h := by exact_mod_cast w783453
  have w845218 : (0 : ℝ) < w964453 h := by linarith
  have w617433 : (w964453 h : ℝ) ≤ h := by rw [hϖ]; linarith
  have w013963 : 1 / (w964453 h : ℝ) ≤ 3 * sc.T⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ w845218 w404670, hϖ]; linarith
  have w286268 : 1 / (w964453 h : ℝ) ≤ 1 := by rw [div_le_one w845218]; exact w521307
  have w428888 : sc.T ≤ 3 * (w964453 h : ℝ) := by rw [hϖ]; linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
  have w394628 : (m : ℝ) ≤ Θ := hS.w937904
  have w263410 : (κ : ℝ) ≤ Θ := hS.w592938
  have w741283 : 1 ≤ κ := by
    have hε := hS.ε_pos
    have w513758 : 1 ≤ ε⁻¹ := by rw [← one_div, le_div_iff₀ hε]; linarith [hS.w421817]
    have h1 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ w513758
    have h2 : (1 : ℝ) ≤ κ := by rw [hS.w219194]; exact h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have w169478 : (1 : ℝ) ≤ κ := by exact_mod_cast w741283
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have w160814 : Real.log N ≤ Θ := hS.w880545
  have w048902 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have w572771 : (1 : ℝ) ≤ κ * m := one_le_mul_of_one_le_of_one_le w169478 hm1
  have w597912 : 0 ≤ Real.log (κ * m) := Real.log_nonneg w572771
  have w232873 : Real.log (κ * m) ≤ Θ ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < κ * m)
    have h2 : (κ : ℝ) * m ≤ Θ * Θ := mul_le_mul w263410 w394628 (by linarith) (by linarith)
    have e : Θ ^ 2 = Θ * Θ := sq Θ
    linarith
  have w386367 := w498504.w548224 hΘ hn3 w052934 hm1 w394628 w169478 w263410 w048902 w160814 w597912 w232873
  have w593899 : 0 ≤ (κ : ℝ) * (m + 1) * (Real.log N + (w779472 + 2) * m + (w779472 + 2) * Real.log (κ * m)) := by
    have a1 := mul_nonneg (by positivity : (0 : ℝ) ≤ (w779472 : ℝ) + 2) w597912
    have a2 := mul_nonneg (by positivity : (0 : ℝ) ≤ (w779472 : ℝ) + 2) (by positivity : (0 : ℝ) ≤ (m : ℝ))
    exact mul_nonneg (by positivity) (by linarith)
  obtain ⟨σ, w274796⟩ : ∃ σ : ℝ, σ = Real.sqrt
      ((κ : ℝ) * (m + 1) * (Real.log N + (w779472 + 2) * m + (w779472 + 2) * Real.log (κ * m)) + 1) := ⟨_, rfl⟩
  have w042606 : σ ^ 2 =
      (κ : ℝ) * (m + 1) * (Real.log N + (w779472 + 2) * m + (w779472 + 2) * Real.log (κ * m)) + 1 := by
    rw [w274796]; exact Real.sq_sqrt (by linarith)
  have hσ1 : 1 ≤ σ := by
    rw [w274796]; simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤
      (κ : ℝ) * (m + 1) * (Real.log N + (w779472 + 2) * m + (w779472 + 2) * Real.log (κ * m)) + 1)
  have w717674 : σ ≤ Θ ^ 3 := by
    rw [w274796]
    calc _ ≤ Real.sqrt ((Θ ^ 3) ^ 2) := Real.sqrt_le_sqrt w386367
      _ = Θ ^ 3 := Real.sqrt_sq (by positivity)
  have w940100 : σ ≤ sc.T := w717674.trans w134156
  have w127306 : σ ≤ sc.T ^ 2 := w940100.trans (le_self_pow₀ w857782 (by norm_num))
  have hcard : Real.log (Fintype.card (w799124 𝓔 N)) ≤ σ ^ 2 := by
    rw [w042606]
    have := w530041.w571668 w779472 𝓔 N hS.m_pos w741283 w608516
    linarith
  have w423033 : 0 ≤ Real.log (σ / sc.T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hσ1 w857782)
  have w654098 : Real.log (σ / sc.T⁻¹) ≤ 2 * Θ := by
    rw [div_inv_eq_mul]
    have h1 : Real.log (σ * sc.T) ≤ Real.log (sc.T * sc.T) :=
      Real.log_le_log (mul_pos (by linarith) w404670) (mul_le_mul_of_nonneg_right w940100 w404670.le)
    have h2 : Real.log (sc.T * sc.T) = Real.log sc.T + Real.log sc.T := Real.log_mul w404670.ne' w404670.ne'
    linarith
  have w080981 : w142918 ((h * sc.T) ^ 9) (sc.T ^ 2) sc.T⁻¹ :=
    w498504.w654594 w957931 w112154 ⟨sc.ω, (pow_le_pow_right₀ w306346 (by omega)).trans hS.w370779.w659948⟩
  have w906346 : w201609 * ((m : ℝ) + 1) ≤ Θ * (2 * Θ) := mul_le_mul w283172 (by linarith) (by positivity) (by linarith)
  have w557209 : 0 ≤ w201609 * ((m : ℝ) + 1) := mul_nonneg (by linarith) (by positivity)
  have w205478 : w201609 * ((m : ℝ) + 1) ≤ 2 * Θ ^ 2 := by linarith [show Θ * (2 * Θ) = 2 * Θ ^ 2 by ring]
  obtain ⟨w254209, w384879⟩ : ∃ w254209 : ℝ, w254209 = w201609 * (m + 1) * σ * (1 + Real.log (σ / sc.T⁻¹)) := ⟨_, rfl⟩
  obtain ⟨w094225, w569289⟩ : ∃ w094225 : ℝ, w094225 = w201609 * (m + 1) * (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9) := ⟨_, rfl⟩
  obtain ⟨w438876, w895996⟩ : ∃ w438876 : ℝ, w438876 = w201609 * (m + 1) * sc.T⁻¹ := ⟨_, rfl⟩
  have w383486 : 0 ≤ w254209 := by
    rw [w384879]; exact mul_nonneg (mul_nonneg w557209 (by linarith)) (by linarith)
  have w184270 : w254209 ≤ Θ ^ 7 := by
    rw [w384879]; exact w498504.w363858 hΘ w557209 w205478 (by linarith) w717674 w423033 w654098
  have w604852 : Real.log ((h * sc.T) ^ 9) = 9 * Real.log (h * sc.T) := by
    rw [Real.log_pow]; push_cast; ring
  have w727036 : 0 ≤ Real.log ((h * sc.T) ^ 9) := by rw [w604852]; linarith
  have w004267 : 9 * Real.log (h * sc.T) ≤ sc.T := by
    have : 9 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith [show Θ ^ 2 = Θ * Θ from sq Θ]
  have w214926 : (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9) ≤ sc.T ^ 13 := by
    rw [w604852]
    have e : (sc.T ^ 2) ^ 6 = sc.T ^ 12 := by ring
    rw [e]
    calc sc.T ^ 12 * (9 * Real.log (h * sc.T)) ≤ sc.T ^ 12 * sc.T :=
          mul_le_mul_of_nonneg_left w004267 (by positivity)
      _ = sc.T ^ 13 := by ring
  have w327424 : 0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9) := mul_nonneg (by positivity) w727036
  have w399712 : w201609 * ((m : ℝ) + 1) ≤ sc.T := by
    have : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
      have a : 2 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith [show Θ * Θ ^ 2 = Θ ^ 3 by ring]
    linarith
  have w853493 : 0 ≤ w094225 := by
    rw [w569289, mul_assoc]; exact mul_nonneg w557209 w327424
  have hDz : w094225 ≤ sc.T ^ 14 := by
    rw [w569289]
    calc w201609 * (m + 1) * (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)
        = (w201609 * (m + 1)) * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) := by ring
      _ ≤ sc.T * sc.T ^ 13 := mul_le_mul w399712 w214926 w327424 (by positivity)
      _ = sc.T ^ 14 := by ring
  have w179835 : 0 < sc.T⁻¹ := inv_pos.mpr w404670
  have w833117 : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w857782
  have w143224 : 0 ≤ w438876 := by rw [w895996]; exact mul_nonneg w557209 w179835.le
  have w294130 : w438876 ≤ 1 := by
    rw [w895996]
    calc w201609 * (m + 1) * sc.T⁻¹ ≤ sc.T * sc.T⁻¹ := mul_le_mul_of_nonneg_right w399712 w179835.le
      _ = 1 := mul_inv_cancel₀ w404670.ne'
  have w428641 : 10 * (h * sc.T ^ 16) ≤ (h * sc.T) ^ 9 / 10 ^ 9 := w498504.w362681 w957931 w112154
  have w351974 : sc.T ^ 14 ≤ 10 * (h * sc.T ^ 16) :=
    (pow_le_pow_right₀ w857782 (by norm_num : 14 ≤ 16)).trans
      ((le_mul_of_one_le_left (by positivity) w420040).trans
        (le_mul_of_one_le_left (mul_nonneg w767044.le (by positivity)) (by norm_num)))
  have hfl : ∀ v : w047857.v617641, v542217 (v211162 (w := w) m v (w877402 𝓔 N)) w254209 w094225 w438876 ∧
      w117493 (v211162 (w := w) m v (w877402 𝓔 N)) ≤ m * σ := by
    intro v
    rw [w384879, w569289, w895996]
    refine hf w w080981 v (w877402 𝓔 N) σ hσ1 w127306 hcard ?_ ?_
    · rw [← w384879]; exact w184270.trans ((w116539 7 (by omega)).trans (le_self_pow₀ w857782 (by norm_num)))
    · rw [← w569289]; exact hDz.trans (w351974.trans w428641)
  have w307600 : (w964453 h : ℝ) * Θ ^ (⌈w201609⌉₊ + 18 * ⌈w854751⌉₊ + w779472 + 20) ≤ R := hS.w492416
  have w973799 : Θ ^ 8 ≤ Θ ^ (⌈w201609⌉₊ + 18 * ⌈w854751⌉₊ + w779472 + 20) := pow_le_pow_right₀ w650868 (by omega)
  have w428898 : Θ ^ 8 ≤ sc.T := w116539 8 (by omega)
  have hR1 : (1 : ℝ) ≤ R := by
    have a : (1 : ℝ) ≤ Θ ^ (⌈w201609⌉₊ + 18 * ⌈w854751⌉₊ + w779472 + 20) := one_le_pow₀ w650868
    exact (one_le_mul_of_one_le_of_one_le w521307 a).trans w307600
  have w516709 : Θ ^ w954241 ≤ sc.T := w116539 w954241 (by omega)
  have w099861 : (R : ℝ) / w964453 h ≤ Θ ^ w954241 := by
    rw [div_le_iff₀ w845218]; linarith
  have w799682 : (R : ℝ) ≤ h * sc.T :=
    hR.trans (mul_le_mul w617433 w516709 (by positivity) (by linarith))
  have w154459 : 0 ≤ Real.log (6 * R) := Real.log_nonneg (by linarith)
  have w566113 : Real.log (6 * R) ≤ 5 + Θ := by
    have h1 : Real.log (6 * R) ≤ Real.log (6 * (h * sc.T)) := Real.log_le_log (by linarith) (by linarith)
    have e : Real.log (6 * (h * sc.T)) = Real.log 6 + Real.log (h * sc.T) :=
      Real.log_mul (by norm_num) (mul_pos w767044 w404670).ne'
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
    linarith
  have w726387 : (R : ℝ) * Real.log (6 * R) / w964453 h ≤ sc.T ^ 2 := by
    have e : (R : ℝ) * Real.log (6 * R) / w964453 h = (R / w964453 h) * Real.log (6 * R) := by ring
    rw [e, sq]
    exact mul_le_mul (w099861.trans w516709) (by linarith) w154459 (by linarith)
  have w221587 : (0 : ℝ) ≤ m * σ := by positivity
  have w563615 : (1 : ℝ) ≤ m * σ := one_le_mul_of_one_le_of_one_le hm1 hσ1
  have w385010 : ((m : ℝ) * σ + w438876 + 1) ^ 2 ≤ 9 * ((m : ℝ) * σ) ^ 2 := w498504.w693106 w563615 w143224 w294130
  have w638303 : ((m : ℝ) * σ) ^ 2 ≤ sc.T ^ 14 := by
    have a : (m : ℝ) * σ ≤ Θ * Θ ^ 3 := mul_le_mul w394628 w717674 (by linarith) (by linarith)
    have b : ((m : ℝ) * σ) ^ 2 ≤ (Θ * Θ ^ 3) ^ 2 := pow_le_pow_left₀ w221587 a 2
    have e : (Θ * Θ ^ 3) ^ 2 = Θ ^ 8 := by ring
    have c : sc.T ≤ sc.T ^ 14 := le_self_pow₀ w857782 (by norm_num)
    linarith
  have hsum : ∑ i : Fin 3, (w364621 (w071925 i) : ℝ) * (fun _ : w047857.v617641 => w094225) (w071925 i) = 10 * w094225 := by
    simp [Fin.sum_univ_three, w071925, w364621]; ring
  have w786682 : w854751 ≤ sc.T := by linarith
  have hc1 : (w964453 h : ℝ) * (4 * w254209 + 4 * w438876 + 2) + 4 ≤ R :=
    w498504.w981063 w521307 w383486 w184270 w143224 w294130 hΘ w973799 w307600
  have w009678 : (R : ℝ) / w964453 h + 4 * w254209 + 4 * w438876 + 10 ≤ sc.T ^ 2 :=
    w498504.w559388 hT (w099861.trans w516709) w184270 w294130 w428898 hΘ
  have hV : (w964453 h : ℝ) * ((m : ℝ) * σ + w438876 + 1) ^ 2 ≤ 9 * (h * sc.T ^ 14) := by
    have a : ((m : ℝ) * σ + w438876 + 1) ^ 2 ≤ 9 * sc.T ^ 14 := by linarith
    have b := mul_le_mul w617433 a (by positivity) w767044.le
    linarith [show h * (9 * sc.T ^ 14) = 9 * (h * sc.T ^ 14) by ring]
  have hc3 : w854751 * (∑ i : Fin 3, (w364621 (w071925 i) : ℝ) * (fun _ : w047857.v617641 => w094225) (w071925 i) +
      w964453 h * ((m : ℝ) * σ + w438876 + 1) ^ 2 + R * Real.log (6 * R) / w964453 h +
      (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) ≤ (h * sc.T) ^ 9 / 10 ^ 9 := by
    rw [hsum]
    refine w498504.w904944 (by linarith) w786682 hDz hV w726387 w214926 hT w420040 ?_ w428641
    have a : 0 ≤ (w964453 h : ℝ) * ((m : ℝ) * σ + w438876 + 1) ^ 2 := by positivity
    have b : 0 ≤ (R : ℝ) * Real.log (6 * R) / w964453 h :=
      div_nonneg (mul_nonneg (by positivity) w154459) w845218.le
    linarith
  have w539097 := (hu w w080981 (w964453 h) w783453 R (fun v => v211162 (w := w) m v (w877402 𝓔 N)) (fun _ => w094225)
    w383486 w143224 w221587 (fun _ => w853493) (fun i => (hfl _).1) (fun i => (hfl _).2) hc1 w009678 hc3).1
  have w427030 : w438876 + sc.T⁻¹ + 1 / (w964453 h : ℝ) ≤ 3 := by linarith
  have w671926 : 0 ≤ w438876 + sc.T⁻¹ + 1 / (w964453 h : ℝ) := by
    have : 0 ≤ 1 / (w964453 h : ℝ) := by positivity
    linarith
  have w103763 : (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) = 5 * m := by push_cast; ring
  have w044310 : 20 * (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) * σ * (1 + Real.log (σ / sc.T⁻¹)) ≤ Θ ^ 7 := by
    rw [w103763]
    have a : 20 * (5 * (m : ℝ)) ≤ 2 * Θ ^ 2 := by
      have b : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ (by linarith)
      nlinarith only [b, w394628, show Θ ^ 2 = Θ * Θ from sq Θ, hΘ]
    exact w498504.w363858 hΘ (by positivity) a (by linarith) w717674 w423033 w654098
  have w774129 : w854751 * (w438876 + sc.T⁻¹ + 1 / (w964453 h : ℝ)) ≤ 3 * Θ := by
    have a := mul_le_mul_of_nonneg_left w427030 (by linarith : (0 : ℝ) ≤ w854751)
    linarith
  have w601357 : (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) ≤ sc.T ^ 2 := by
    rw [w103763]
    have a : (5 : ℝ) * m ≤ sc.T := by
      have b : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ w423507.le
      linarith [show Θ ^ 2 = Θ * Θ from sq Θ]
    exact a.trans (le_self_pow₀ w857782 (by norm_num))
  have w944431 : 10 * sc.T ≤ sc.T ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) w404670.le
  have w569335 : 3 * ((R : ℝ) / w964453 h) + w854751 * (w438876 + sc.T⁻¹ + 1 / (w964453 h : ℝ)) ≤ sc.T ^ 2 := by
    linarith
  have w424376 : 3 * ((R : ℝ) / w964453 h) + w854751 * (w438876 + sc.T⁻¹ + 1 / (w964453 h : ℝ)) +
      20 * (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) * σ * (1 + Real.log (σ / sc.T⁻¹)) + 1 ≤ sc.T ^ 2 := by
    have a : Θ ^ 7 ≤ sc.T := w116539 7 (by omega)
    linarith
  have w022392 : 0 ≤ ∑ i : Fin 3, (w364621 (w071925 i) : ℝ) * (fun _ : w047857.v617641 => w094225) (w071925 i) := by
    rw [hsum]; linarith
  have w058356 : ∑ i : Fin 3, (w364621 (w071925 i) : ℝ) * (fun _ : w047857.v617641 => w094225) (w071925 i) +
      w854751 * (w964453 h * ((m : ℝ) * σ + w438876 + 1) ^ 2 + R * Real.log (6 * R) / w964453 h +
        (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) ≤ (h * sc.T) ^ 9 / 10 ^ 9 := by
    have a : ∑ i : Fin 3, (w364621 (w071925 i) : ℝ) * (fun _ : w047857.v617641 => w094225) (w071925 i) ≤
        w854751 * ∑ i : Fin 3, (w364621 (w071925 i) : ℝ) * (fun _ : w047857.v617641 => w094225) (w071925 i) :=
      le_mul_of_one_le_left w022392 w488229
    have e : w854751 * (∑ i : Fin 3, (w364621 (w071925 i) : ℝ) * (fun _ : w047857.v617641 => w094225) (w071925 i) +
        w964453 h * ((m : ℝ) * σ + w438876 + 1) ^ 2 + R * Real.log (6 * R) / w964453 h +
        (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) =
        w854751 * ∑ i : Fin 3, (w364621 (w071925 i) : ℝ) * (fun _ : w047857.v617641 => w094225) (w071925 i) +
        w854751 * (w964453 h * ((m : ℝ) * σ + w438876 + 1) ^ 2 + R * Real.log (6 * R) / w964453 h +
        (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) := by ring
    linarith
  have w469651 := v477383.w499848 w080981 ((5 : ℝ≥0) * (m : ℝ≥0)) w601357 hσ1 w127306 hcard w569335 w424376 w058356 w539097
  unfold w204465 w954675
  refine v477383.w975957 w469651 ?_ ?_ ?_
  ·
    have w462571 : Θ ^ w954241 * Θ ^ 8 ≤ Θ ^ (w954241 + (⌈w201609⌉₊ + 18 * ⌈w854751⌉₊ + w779472 + 20)) := by
      rw [← pow_add]; exact pow_le_pow_right₀ w650868 (by omega)
    exact (w498504.w801520 hΘ (one_le_pow₀ w650868) w099861 w774129 w044310).trans w462571
  ·
    obtain ⟨K, w243701⟩ : ∃ K : ℝ, K = (⌈w201609⌉₊ : ℝ) + 18 * (⌈w854751⌉₊ : ℝ) + w779472 + 20 := ⟨_, rfl⟩
    rw [w784561, ← w243701]
    have w537371 : 18 * w854751 ≤ K := by rw [w243701]; linarith only [w325805, hn1, hn3]
    have w714607 : (w779472 : ℝ) + 2 ≤ K := by rw [w243701]; linarith only [hn1, hn2]
    have w455298 : (20 : ℝ) ≤ K := by rw [w243701]; linarith only [hn1, hn2, hn3]
    have w192755 : Real.log N + (w779472 + 2) * m + (w779472 + 2) * Real.log (κ * m) ≤
        Real.log N + K * m + K * Real.log (κ * m) := by
      have h1 : ((w779472 : ℝ) + 2) * m ≤ K * m := mul_le_mul_of_nonneg_right w714607 (by positivity)
      have h2 : ((w779472 : ℝ) + 2) * Real.log (κ * m) ≤ K * Real.log (κ * m) :=
        mul_le_mul_of_nonneg_right w714607 w597912
      linarith
    have w152520 : (1 : ℝ) ≤ Real.log N + K * m + K * Real.log (κ * m) := by
      have h1 : (20 : ℝ) * 1 ≤ K * m := mul_le_mul w455298 hm1 (by norm_num) (by linarith)
      have h2 : 0 ≤ K * Real.log (κ * m) := mul_nonneg (by linarith) w597912
      linarith
    have w119855 : (1 : ℝ) ≤ κ * (m + 1) * (Real.log N + K * m + K * Real.log (κ * m)) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le w169478 (by linarith)) w152520
    have w226872 : (κ : ℝ) * (m + 1) * (Real.log N + (w779472 + 2) * m + (w779472 + 2) * Real.log (κ * m)) + 1 ≤
        2 * (κ * (m + 1) * (Real.log N + K * m + K * Real.log (κ * m))) := by
      have := mul_le_mul_of_nonneg_left w192755 (by positivity : (0 : ℝ) ≤ κ * (m + 1))
      linarith
    obtain ⟨w391041, w830699⟩ : ∃ w391041 : ℝ, w391041 = κ * (m + 1) * (Real.log N + K * m + K * Real.log (κ * m)) := ⟨_, rfl⟩
    rw [← w830699] at w226872 w119855 ⊢
    have w717947 : 0 ≤ w391041 := by linarith
    have hsq : ((m : ℝ) * σ + w438876 + 1) ^ 2 ≤ 18 * ((m : ℝ) ^ 2 * w391041) := by
      have a : ((m : ℝ) * σ) ^ 2 = (m : ℝ) ^ 2 * σ ^ 2 := by ring
      have b := mul_le_mul_of_nonneg_left w226872 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2)
      rw [← w042606] at b
      linarith
    have hP : w854751 * ((w964453 h : ℝ) * ((m : ℝ) * σ + w438876 + 1) ^ 2) ≤ K * w964453 h * m ^ 2 * w391041 := by
      have h0 : (0 : ℝ) ≤ w964453 h * ((m : ℝ) ^ 2 * w391041) := by positivity
      have h1 : w854751 * ((w964453 h : ℝ) * ((m : ℝ) * σ + w438876 + 1) ^ 2) ≤
          w854751 * ((w964453 h : ℝ) * (18 * ((m : ℝ) ^ 2 * w391041))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq w845218.le) (by linarith)
      have h2 : 18 * w854751 * ((w964453 h : ℝ) * ((m : ℝ) ^ 2 * w391041)) ≤ K * ((w964453 h : ℝ) * ((m : ℝ) ^ 2 * w391041)) :=
        mul_le_mul_of_nonneg_right w537371 h0
      have e1 : w854751 * ((w964453 h : ℝ) * (18 * ((m : ℝ) ^ 2 * w391041))) = 18 * w854751 * ((w964453 h : ℝ) * ((m : ℝ) ^ 2 * w391041)) := by
        ring
      have e2 : K * ((w964453 h : ℝ) * ((m : ℝ) ^ 2 * w391041)) = K * w964453 h * m ^ 2 * w391041 := by ring
      linarith
    have w555686 : w854751 ≤ Θ := by linarith
    have hX1 : w854751 * ((R : ℝ) * Real.log (6 * R) / w964453 h) ≤ Θ * sc.T ^ 2 :=
      mul_le_mul w555686 w726387 (div_nonneg (mul_nonneg (by positivity) w154459) w845218.le) (by linarith)
    have hX2 : w854751 * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) ≤ Θ * sc.T ^ 13 :=
      mul_le_mul w555686 w214926 w327424 (by linarith)
    rw [hsum]
    exact w498504.w301640 hDz hP hX1 hX2 w214926 w671688 hT (w630199 15 (by omega))
  ·
    rw [w895996, w103763]
    exact w498504.w401922 hΘ w404670 (by rw [← pow_mul]; exact w116539 200 (by omega)) (by linarith)
      (by linarith) w394628 w557209 w906346 w845218 w428888

end w920300.Base
