module

public import P.M91135

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w193164

open w883580 w357961 w357961.w080701 w903466 w920300.w502244

theorem w521419 {ω : v052466} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.v820467 Y ζ) (hζ : ζ ≤ ζ') : ω.v820467 Y ζ' := by
  intro P hP
  obtain ⟨h1, h2⟩ := h P hP
  refine ⟨h1, h2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg Y)

theorem w513973 {c c' : ℕ} (hc : 2 * c' + 10 ≤ c) {Θ : ℝ} {sc : w816080} {h η : ℝ} {M : ℕ}
    (hE : w579524 c Θ sc h η M) {t : ℝ≥0} (ht : sc.T ^ c ≤ (t : ℝ)) (w125360 : (t : ℝ) ≤ h) :
    w579524 c' Θ sc h η M ∧ sc.T ^ c' ≤ (t : ℝ) ∧ ((t : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ ∧
      sc.e ≤ (sc.T ^ c')⁻¹ ∧ sc.T ^ 10 ≤ (t : ℝ) ∧ 1 ≤ t := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hE.w350050.1
  have w857782 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hcc : c' ≤ c := by omega
  have w754179 : 10 ≤ c := by omega
  have w236722 : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ w857782 hcc
  have w706041 : 1 ≤ sc.T ^ c := one_le_pow₀ w857782
  have w420040 : 1 ≤ h := w706041.trans hE.w935568
  have w646872 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w420040 w857782
  have w417284 : 1 ≤ sc.G := w857782.trans sc.w935568
  have hΘ : 1 ≤ Θ := by
    have h3 : Real.exp 1 ≤ sc.T := by
      have he := Real.exp_one_lt_d9
      norm_num at he
      have w369358 : (3 : ℝ) ≤ sc.T :=
        le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT
      exact le_of_lt (lt_of_lt_of_le (he.trans (by norm_num)) w369358)
    have w463900 : (1 : ℝ) ≤ Real.log sc.T :=
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) h3
    exact w463900.trans hE.w943696
  have w237493 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) w236722
  have hcR : -(c : ℝ) ≤ -(c' : ℝ) := by
    have : (c' : ℝ) ≤ c := by exact_mod_cast hcc
    linarith
  have w556666 : w579524 c' Θ sc h η M :=
    { w350050 := hE.w350050
      w174030 := hE.w174030.trans w237493
      w669941 := hE.w669941
      w406919 := (pow_le_pow_right₀ w646872 hcc).trans hE.w406919
      w659948 := (pow_le_pow_right₀ w646872 hcc).trans hE.w659948
      w537392 := hE.w537392
      thin := w521419 hE.thin w237493
      w272391 := hE.w272391
      w919198 := (pow_le_pow_right₀ w646872 hcc).trans hE.w919198
      w412723 := (pow_le_pow_right₀ hΘ hcc).trans hE.w412723
      w935568 := w236722.trans hE.w935568
      w219237 := hE.w219237
      w890138 := hE.w890138
      w551512 := hE.w551512.trans (Real.rpow_le_rpow_of_exponent_le hΘ hcR)
      w943696 := hE.w943696
      w767261 := hE.w767261
      w848283 := hE.w848283
      w835297 := hE.w835297
      w694232 := (pow_le_pow_right₀ w417284 hcc).trans hE.w694232 }
  refine ⟨w556666, w236722.trans ht, ?_, hE.w174030.trans w237493, (pow_le_pow_right₀ w857782 w754179).trans ht, ?_⟩
  · have w846707 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
    have w404670 : (0 : ℝ) ≤ sc.T := zero_le_one.trans w857782
    have w736210 : (0 : ℝ) ≤ sc.G := zero_le_one.trans w417284
    have hm1 : 1 ≤ max (h * sc.T) sc.G := w646872.trans (le_max_left _ _)
    have w728137 : (t : ℝ) * sc.G * sc.T ≤ max (h * sc.T) sc.G * max (h * sc.T) sc.G :=
      calc (t : ℝ) * sc.G * sc.T = ((t : ℝ) * sc.T) * sc.G := by ring
        _ ≤ (h * sc.T) * sc.G :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w125360 w404670) w736210
        _ ≤ max (h * sc.T) sc.G * max (h * sc.T) sc.G :=
          mul_le_mul (le_max_left _ _) (le_max_right _ _) w736210 (zero_le_one.trans hm1)
    have w462571 : ((t : ℝ) * sc.G * sc.T) ^ c' ≤ max (h * sc.T) sc.G ^ c :=
      calc ((t : ℝ) * sc.G * sc.T) ^ c'
          ≤ (max (h * sc.T) sc.G * max (h * sc.T) sc.G) ^ c' :=
            pow_le_pow_left₀ (mul_nonneg (mul_nonneg w846707 w736210) w404670) w728137 c'
        _ = max (h * sc.T) sc.G ^ (2 * c') := by rw [← sq, ← pow_mul]
        _ ≤ max (h * sc.T) sc.G ^ c := pow_le_pow_right₀ hm1 (by omega)
    refine w462571.trans ?_
    rcases max_cases (h * sc.T) sc.G with ⟨w978027, _⟩ | ⟨w978027, _⟩
    · rw [w978027]; exact hE.w659948
    · rw [w978027]; exact hE.w694232
  · have h1t : (1 : ℝ) ≤ t := w706041.trans ht
    exact_mod_cast h1t

end w920300.w502244.w193164
