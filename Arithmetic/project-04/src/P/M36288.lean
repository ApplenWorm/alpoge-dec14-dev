module

public import P.M45620

public section

namespace w387988.w593100

open w351061 IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma w115805 (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    1 < v.valuation F x ↔ w698702 v x < 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [w698702]
  · rw [w698702, neg_lt_zero, ← WithZero.log_one,
      WithZero.log_lt_log one_ne_zero ((Valuation.ne_zero_iff _).2 hx)]

private lemma w092171 (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    0 ≤ w698702 v (n : F) := by
  have h : v.valuation F (n : F) ≤ 1 := by
    simpa using v.valuation_le_one (K := F) (n : 𝓞 F)
  rcases eq_or_ne (v.valuation F (n : F)) 0 with h0 | h0
  · simp [w698702, h0]
  · rw [w698702, neg_nonneg, ← WithZero.log_one]
    exact (WithZero.log_le_log h0 one_ne_zero).2 h

private lemma w028604 {p : ℕ} (hp : 2 ≤ p) {a b : ℤ} (hb : 0 ≤ b)
    (h : a < 0 → (p : ℤ) ∣ a ∨ -((p : ℤ) ^ 2 - 1) * a ≤ 12 * b) :
    (if a < 0 then 1 else 0 : ℝ) ≤ max (-(a : ℝ)) 0 / p + 12 * b / ((p : ℝ) ^ 2 - 1) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hq : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
  have h1 : 0 ≤ max (-(a : ℝ)) 0 / p := div_nonneg (le_max_right _ _) (by positivity)
  have h2 : 0 ≤ 12 * (b : ℝ) / ((p : ℝ) ^ 2 - 1) := div_nonneg (by positivity) hq.le
  split_ifs with ha
  · rcases h ha with hd | hd
    · have hle : (p : ℤ) ≤ -a := Int.le_of_dvd (by omega) (dvd_neg.2 hd)
      have : 1 ≤ max (-(a : ℝ)) 0 / p := by
        rw [le_div_iff₀ (by positivity), one_mul]
        exact le_max_of_le_left (by exact_mod_cast hle)
      linarith
    · have : 1 ≤ 12 * (b : ℝ) / ((p : ℝ) ^ 2 - 1) := by
        rw [le_div_iff₀ hq, one_mul]
        have hd' : -((p : ℝ) ^ 2 - 1) * a ≤ 12 * b := by exact_mod_cast hd
        have ha' : (a : ℝ) ≤ -1 := by exact_mod_cast (by omega : a ≤ -1)
        nlinarith
      linarith
  · linarith

theorem w812680 : w921356 := by
  intro hS F _ _ p j hp hj
  classical
  rw [w280357, ht]
  obtain ⟨w316654, -, w190862⟩ := hS F j
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  obtain ⟨hfp, w728137, -⟩ := hS F (p : F)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hq : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
  set N : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have w595136 : ∀ v, 0 ≤ N v := fun v => Real.log_natCast_nonneg _
  set s := (w316654.union hfp).toFinset
  have hsj : ∀ v, v ∉ s → w698702 v j = 0 := fun v w573381 => by
    by_contra h; exact w573381 (by simp [s, h])
  have w217862 : ∀ v, v ∉ s → w698702 v (p : F) = 0 := fun v w573381 => by
    by_contra h; exact w573381 (by simp [s, h])
  have w937357 : (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F j), N v) =
      ∑ v ∈ s, if w698702 v j < 0 then N v else 0 := by
    simp_rw [finsum_eq_if, w115805]
    refine finsum_eq_sum_of_support_subset _ fun v w573381 => ?_
    by_contra h
    simp [hsj v h] at w573381
  have w244452 : (∑ᶠ v : HeightOneSpectrum (𝓞 F), max (-(w698702 v j : ℝ)) 0 * N v) =
      ∑ v ∈ s, max (-(w698702 v j : ℝ)) 0 * N v := by
    refine finsum_eq_sum_of_support_subset _ fun v w573381 => ?_
    by_contra h
    simp [hsj v h] at w573381
  have hprime : (∑ᶠ v : HeightOneSpectrum (𝓞 F), (w698702 v (p : F) : ℝ) * N v) =
      ∑ v ∈ s, (w698702 v (p : F) : ℝ) * N v := by
    refine finsum_eq_sum_of_support_subset _ fun v w573381 => ?_
    by_contra h
    simp [w217862 v h] at w573381
  have w800614 : ∑ v ∈ s, (w698702 v (p : F) : ℝ) * N v = finrank ℚ F * log p := by
    rw [← hprime, w728137 hp0]
    simp [Embeddings.card]
  have w075085 : 0 ≤ ∑ σ : F →+* ℂ, log (max 1 ‖σ j‖) :=
    Finset.sum_nonneg fun σ _ => Real.log_nonneg (le_max_left _ _)
  have hlt : ∑ v ∈ s, max (-(w698702 v j : ℝ)) 0 * N v ≤ Height.logHeight₁ j := by
    rw [w190862, ← w244452]
    linarith
  have hsum : (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F j), N v) ≤
      Height.logHeight₁ j / p + 12 * (finrank ℚ F * log p) / ((p : ℝ) ^ 2 - 1) := by
    rw [w937357, ← w800614]
    calc (∑ v ∈ s, if w698702 v j < 0 then N v else 0)
        ≤ ∑ v ∈ s, (max (-(w698702 v j : ℝ)) 0 / p +
            12 * (w698702 v (p : F) : ℝ) / ((p : ℝ) ^ 2 - 1)) * N v := by
          refine Finset.sum_le_sum fun v _ => ?_
          have := mul_le_mul_of_nonneg_right
            (w028604 hp.two_le (w092171 v p) (hj v)) (w595136 v)
          split_ifs at this ⊢ <;> linarith
      _ = (∑ v ∈ s, max (-(w698702 v j : ℝ)) 0 * N v) / p +
            12 * (∑ v ∈ s, (w698702 v (p : F) : ℝ) * N v) / ((p : ℝ) ^ 2 - 1) := by
          rw [Finset.sum_div, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          ring
      _ ≤ _ := by gcongr
  have w463900 : 12 * log p / ((p : ℝ) ^ 2 - 1) ≤ 12 := by
    rw [div_le_iff₀ hq]
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < p)
    nlinarith
  calc _ ≤ (Height.logHeight₁ j / p + 12 * (finrank ℚ F * log p) / ((p : ℝ) ^ 2 - 1)) /
        finrank ℚ F := by gcongr
    _ = 1 / p * (Height.logHeight₁ j / finrank ℚ F) + 12 * log p / ((p : ℝ) ^ 2 - 1) := by
        field_simp
    _ ≤ _ := by
        have h80 : ((w452801 : ℕ) : ℝ) = 80 := by norm_num [w452801]
        linarith

end w387988.w593100
