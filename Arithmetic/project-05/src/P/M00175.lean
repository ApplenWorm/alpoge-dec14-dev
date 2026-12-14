module
public import P.M15260
public import P.M99787
public import P.M30933
public import P.M65979
public import P.M45196
public import P.M33373

@[expose] public section

namespace w387988

open NumberField IsDedekindDomain Module Polynomial w351061

variable {F : Type} [Field F] [NumberField F]

private theorem w398225 (v : HeightOneSpectrum (𝓞 F)) {e : F}
    (he : IsIntegral ℤ e) : v.valuation F e ≤ 1 :=
  v.valuation_le_one (K := F) (⟨e, he⟩ : 𝓞 F)

private theorem w470936 {S : Finset (HeightOneSpectrum (𝓞 F))} {m : ℕ}
    {z : F} (h : w898727 S m z) {v : HeightOneSpectrum (𝓞 F)} (w573381 : v ∉ S)
    (hz : v.valuation F z < 1) : v.valuation F z ≤ WithZero.exp (-(m : ℤ)) := by
  obtain ⟨w, hw0, hw⟩ := h v w573381
  have hvw : v.valuation F w ≠ 0 := (Valuation.ne_zero_iff _).mpr hw0
  have hz' : v.valuation F z = v.valuation F w ^ m := by
    rw [map_div₀, map_pow] at hw
    exact (div_eq_one_iff_eq (pow_ne_zero _ hvw)).mp hw
  rw [hz'] at hz ⊢
  have hlt : v.valuation F w < 1 := by
    by_contra w112245
    rw [not_lt] at w112245
    exact absurd hz (not_lt.mpr (one_le_pow_of_one_le' w112245 m))
  have hle : v.valuation F w ≤ WithZero.exp (-1) := by
    rw [← WithZero.exp_log hvw] at hlt ⊢
    rw [WithZero.exp_lt_one_iff] at hlt
    rw [WithZero.exp_le_exp]
    omega
  calc v.valuation F w ^ m ≤ WithZero.exp (-1) ^ m := pow_le_pow_left' hle m
    _ = WithZero.exp (-(m : ℤ)) := by
      rw [← WithZero.exp_nsmul]
      congr 1
      simp

theorem w720691 : w649756 := by
  classical
  intro d A hA F _ _ hd S m e₁ e₂ x hm he₁ he₂ he hx hx₁ hx₂ hp₁ hp₂
  set δ := e₂ - e₁ with hδ
  have w522544 : δ ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  set ξ := (x - e₁) / δ with hξ
  have w218222 : ξ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hx₁) w522544
  have w466411 : ξ - 1 = (x - e₂) / δ := by
    rw [hξ, div_sub_one w522544, hδ]
    ring
  have w512697 : ξ ≠ 1 := by
    intro h
    have : (x - e₂) / δ = 0 := by rw [← w466411, h, sub_self]
    exact div_ne_zero (sub_ne_zero.mpr hx₂) w522544 this
  have w781178 : x = e₁ + ξ * δ := by
    rw [hξ, div_mul_cancel₀ _ w522544]
    ring
  set T := S ∪ w241348 δ with hT
  have w527969 : ∀ v ∉ T, v.valuation F δ = 1 := by
    intro v w573381
    simp only [hT, Finset.mem_union, not_or] at w573381
    by_contra h
    exact w573381.2 ((w172054 w522544).mpr h)
  have hST : ∀ v ∉ T, v ∉ S := fun v w573381 w651042 => w573381 (Finset.mem_union_left _ w651042)
  have hsub : ∀ v ∉ T, ∀ e : F, IsIntegral ℤ e → v.valuation F (x - e) ≤ 1 := by
    intro v w573381 e w681963
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (hx v (hST v w573381)) (w398225 v w681963))
  have w577378 : ∀ v ∉ T, v.valuation F ξ = v.valuation F (x - e₁) := by
    intro v w573381
    rw [hξ, map_div₀, w527969 v w573381, div_one]
  have w920748 : ∀ v ∉ T, v.valuation F (ξ - 1) = v.valuation F (x - e₂) := by
    intro v w573381
    rw [w466411, map_div₀, w527969 v w573381, div_one]
  have hm0 : 0 < m := by omega
  set r : ℕ := ⌈ht ξ⌉₊ + 1 with hr
  have hr0 : 0 < r := Nat.succ_pos _
  have w239852 := w943118 w218222 w512697 T m m r hm0 hm0 hr0
    (fun v w573381 h => by
      rw [w577378 v w573381] at h ⊢
      exact w470936 hp₁ (hST v w573381) h)
    (fun v w573381 h => by
      rw [w577378 v w573381] at h
      exact absurd (hsub v w573381 e₁ he₁) (not_le.mpr h))
    (fun v w573381 h => by
      rw [w920748 v w573381] at h ⊢
      exact w470936 hp₂ (hST v w573381) h)
  have w608555 := w552000 ξ
  have w882164 := w552000 e₁
  have w730038 := w552000 e₂
  have w753407 := w875128 S
  have w308160 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have w239942 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have w078760 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hr1 : ht ξ / r ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hr0), hr]
    push_cast
    linarith [Nat.le_ceil (ht ξ)]
  have w621462 : ht ξ / m ≤ ht ξ / 3 := div_le_div_of_nonneg_left w608555 (by norm_num) w078760
  have w877824 : ht (ξ - 1) ≤ ht ξ + Real.log 2 := by
    simpa using w727055 ξ 1
  have w397279 : ht (ξ - 1) / m ≤ (ht ξ + Real.log 2) / 3 := by
    calc ht (ξ - 1) / m ≤ (ht ξ + Real.log 2) / m := by gcongr
      _ ≤ (ht ξ + Real.log 2) / 3 := div_le_div_of_nonneg_left (by linarith) (by norm_num) w078760
  have w797538 : ht δ ≤ ht e₂ + ht e₁ + Real.log 2 := w727055 e₂ e₁
  have w438916 : w698540 T ≤ w698540 S + 2 * ht δ :=
    le_trans (w079263 _ _) (by linarith [w790976 δ])
  have habc := hA F hd ξ w218222 w512697
  have hxh : ht x ≤ ht e₁ + ht ξ + ht δ + Real.log 2 := by
    rw [w781178]
    linarith [w080101 e₁ (ξ * δ), w748277 ξ δ]
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hA' : A * (1 + Real.log |(discr F : ℝ)|) ≤ |A| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have w072413 := abs_nonneg A
  nlinarith [mul_nonneg w072413 w882164, mul_nonneg w072413 w730038, mul_nonneg w072413 w753407,
    mul_nonneg w072413 hD]

end w387988
