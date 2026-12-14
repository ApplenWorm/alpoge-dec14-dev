module

public import P.M65327
public import P.M48366

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w129412

open w883580 w357961 w357961.w080701 w903466 w920300.w502244

private lemma w861736 {T a b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hab : b + 1 / 1000 ≤ a) :
    T ^ (-a) ≤ T ^ (-b) / 10 ^ 5 := by
  have w857782 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have w404670 : (0 : ℝ) < T := lt_of_lt_of_le one_pos w857782
  have w619423 : (10 : ℝ) ^ 5 ≤ T ^ (a - b) := by
    have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (10 : ℝ) ^ 5 = ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) := h1.symm
      _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
      _ ≤ T ^ (a - b) := Real.rpow_le_rpow_of_exponent_le w857782 (by linarith)
  have hsplit : T ^ (-a) = T ^ (-b) * (T ^ (a - b))⁻¹ := by
    rw [← Real.rpow_neg w404670.le, ← Real.rpow_add w404670]
    ring_nf
  rw [hsplit, div_eq_mul_inv]
  gcongr

theorem w319290 {sc : w816080} (hT : w648824.w841544 sc) {M P : ℕ} (hM : 1 ≤ M) (hP : 2 * P ≤ M)
    (w463283 : (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {t : ℝ≥0} (ht : sc.T ^ 10 ≤ (t : ℝ)) {δ o' x : ℝ} (ho' : 0 ≤ o')
    (hx : 0 ≤ x) :
    (δ * Real.sqrt M + w648824.v670591 sc 2 * Real.sqrt M + 20 * max o' (M * sc.e) + 100 / t +
        2 * (Real.sqrt P * (x / 2 + o₁ sc + 30 / t) + M * (w648824.v670591 sc 1 + 30 / t)) +
        w648824.v670591 sc 3 * Real.sqrt M + 10 / t) / Real.sqrt M + 2 * w648824.v670591 sc 1 ≤
      δ + 100 * o' + 2 * o₁ sc + 100 / t + x := by
  obtain ⟨w798747, -, he⟩ := hT
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w798747
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  set o := o₁ sc with w296684
  set s := Real.sqrt (M : ℝ) with w039754
  set p := Real.sqrt (P : ℝ) with w218842
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hs1 : 1 ≤ s := by rw [w039754]; exact Real.one_le_sqrt.mpr hM1
  have hs0 : 0 < s := by linarith
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hss : s * s = M := Real.mul_self_sqrt (by positivity)
  have hpp : p * p = P := Real.mul_self_sqrt (by positivity)
  have w551916 : 2 * (P : ℝ) ≤ M := by exact_mod_cast hP
  have w630804 : s ≤ M := by nlinarith
  have hp2 : 2 * p ≤ 1.42 * s := by nlinarith
  have hps : p ≤ s := by linarith
  have w116903 : 0 < o := by rw [w296684, o₁, w648824.v670591]; exact Real.rpow_pos_of_pos w404670 _
  have w957931 : (0 : ℝ) < sc.T ^ 10 := by positivity
  have w846707 : (0 : ℝ) < t := lt_of_lt_of_le w957931 ht
  have ho : o = sc.T ^ (-(1 / 243 : ℝ)) := by rw [w296684, o₁, w648824.v670591]; norm_num
  have w400209 : w648824.v670591 sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by rw [w648824.v670591]; norm_num
  have w238992 : w648824.v670591 sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by rw [w648824.v670591]; norm_num
  have w303042 : w648824.v670591 sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by rw [w648824.v670591]; norm_num
  have w456038 : w648824.v670591 sc 1 ≤ o / 10 ^ 5 := by rw [w400209, ho]; exact w861736 w798747 (by norm_num)
  have w475049 : w648824.v670591 sc 2 ≤ o / 10 ^ 5 := by rw [w238992, ho]; exact w861736 w798747 (by norm_num)
  have w303567 : w648824.v670591 sc 3 ≤ o / 10 ^ 5 := by rw [w303042, ho]; exact w861736 w798747 (by norm_num)
  have w243357 : M * w648824.v670591 sc 1 ≤ o / 10 ^ 5 := by
    calc (M : ℝ) * w648824.v670591 sc 1 ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) := by
          rw [w400209]; gcongr
      _ = sc.T ^ (-(1 / 3 - 1 / 1000 : ℝ)) := by rw [← Real.rpow_add w404670]; ring_nf
      _ ≤ o / 10 ^ 5 := by rw [ho]; exact w861736 w798747 (by norm_num)
  have w515722 : M * sc.e ≤ o / 10 ^ 5 := by
    calc (M : ℝ) * sc.e ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-20 : ℝ) :=
          (mul_le_mul_of_nonneg_left he (by positivity)).trans
            (mul_le_mul_of_nonneg_right w463283 (Real.rpow_nonneg w404670.le _))
      _ = sc.T ^ (-(20 - 1 / 1000 : ℝ)) := by rw [← Real.rpow_add w404670]; ring_nf
      _ ≤ o / 10 ^ 5 := by rw [ho]; exact w861736 w798747 (by norm_num)
  have w001662 : M / (t : ℝ) ≤ o / 10 ^ 5 := by
    have hti : (1 : ℝ) / t ≤ sc.T ^ (-(10 : ℝ)) := by
      have w754179 : sc.T ^ (10 : ℝ) = sc.T ^ (10 : ℕ) := by exact_mod_cast Real.rpow_natCast sc.T 10
      rw [Real.rpow_neg w404670.le, w754179, one_div]
      exact inv_anti₀ w957931 ht
    calc (M : ℝ) / t = M * (1 / t) := by ring
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-(10 : ℝ)) := by gcongr
      _ = sc.T ^ (-(10 - 1 / 1000 : ℝ)) := by rw [← Real.rpow_add w404670]; ring_nf
      _ ≤ o / 10 ^ 5 := by rw [ho]; exact w861736 w798747 (by norm_num)
  have hu : (0 : ℝ) ≤ (t : ℝ)⁻¹ := inv_nonneg.mpr w846707.le
  have w918360 : (M : ℝ) * (t : ℝ)⁻¹ ≤ o / 10 ^ 5 := by rw [← div_eq_mul_inv]; exact w001662
  have f1 : (t : ℝ)⁻¹ ≤ M * (t : ℝ)⁻¹ := le_mul_of_one_le_left hu hM1
  have f2 : p * (t : ℝ)⁻¹ ≤ M * (t : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (hps.trans w630804) hu
  have w207706 : (t : ℝ)⁻¹ ≤ s * (t : ℝ)⁻¹ := le_mul_of_one_le_left hu hs1
  have w816711 : p * x ≤ s * x := mul_le_mul_of_nonneg_right hps hx
  have w337210 : 2 * p * o ≤ 1.42 * s * o := mul_le_mul_of_nonneg_right hp2 w116903.le
  have w182488 : o ≤ s * o := le_mul_of_one_le_left w116903.le hs1
  have w544219 : o' ≤ s * o' := le_mul_of_one_le_left ho' hs1
  have w075745 : 0 ≤ s * o' := mul_nonneg hs0.le ho'
  have g1 : w648824.v670591 sc 1 * s ≤ o / 10 ^ 5 * s := mul_le_mul_of_nonneg_right w456038 hs0.le
  have g2 : w648824.v670591 sc 2 * s ≤ o / 10 ^ 5 * s := mul_le_mul_of_nonneg_right w475049 hs0.le
  have w731638 : w648824.v670591 sc 3 * s ≤ o / 10 ^ 5 * s := mul_le_mul_of_nonneg_right w303567 hs0.le
  have hmax : max o' (M * sc.e) ≤ o' + o / 10 ^ 5 :=
    max_le (by linarith [w116903]) (by linarith [w515722])
  rw [div_add' _ _ _ hs0.ne', div_le_iff₀ hs0]
  simp only [div_eq_mul_inv]
  simp only [div_eq_mul_inv] at w243357 g1 g2 w731638 hmax
  linarith [w243357, g1, g2, w731638, hmax, f1, f2, w207706, w816711, w337210, w182488, w544219, w075745, w918360]

end w920300.w502244.w129412
