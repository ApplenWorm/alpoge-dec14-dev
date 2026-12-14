module
public import P.M95243
public import P.M99787

@[expose] public section

namespace w439130.v262029.v131027

open w351061 w387988 IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma w837992 (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    posLog (FinitePlace.equivHeightOneSpectrum.symm v x⁻¹) =
      ((max 0 (w698702 v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [w698702]
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  have w107972 : v.valuation F x⁻¹ = WithZero.exp (w698702 v x) := by
    rw [map_inv₀, w698702, WithZero.exp_neg, WithZero.exp_log h0]
  have hN : (0 : ℝ) < log (Ideal.absNorm v.asIdeal) :=
    log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding', w107972,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  change posLog (((Ideal.absNorm v.asIdeal : NNReal) ^ w698702 v x : NNReal) : ℝ) = _
  rw [NNReal.coe_zpow, NNReal.coe_natCast]
  change max 0 (log ((Ideal.absNorm v.asIdeal : ℝ) ^ w698702 v x)) = _
  rw [log_zpow, Int.cast_max, Int.cast_zero, max_mul_of_nonneg _ _ hN.le, zero_mul]

private lemma w484421 (x : F) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), ((max 0 (w698702 v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) /
      finrank ℚ F ≤ ht x := by
  rw [ht, ← Height.logHeight₁_inv x, NumberField.logHeight₁_eq,
    ← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  simp_rw [w837992]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg)

private lemma w420697 (x : F) : ht (x - 1728) ≤ ht x + log 3456 := by
  have h1728 : ht (1728 : F) = log 1728 := by
    have h := w602686 (F := F) 1728
    norm_num at h
    exact h
  have w457592 : log (3456 : ℝ) = log 1728 + log 2 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  have h := w727055 x 1728
  linarith

private lemma w154064 (v : HeightOneSpectrum (𝓞 F)) {m : ℕ} (hm : (m : F) ≠ 0)
    (w573381 : v.valuation F (m : F) ≠ 1) : 1 ≤ w698702 v (m : F) := by
  have h0 : v.valuation F (m : F) ≠ 0 := by simpa using hm
  have hle : v.valuation F (m : F) ≤ 1 := by
    simpa using v.valuation_le_one (m : 𝓞 F)
  have hlt := lt_of_le_of_ne hle w573381
  rw [← WithZero.exp_log h0, WithZero.exp_lt_one_iff] at hlt
  rw [w698702]
  omega

private lemma w789346 (m : ℕ) (hm : 1 ≤ m) :
    (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) ≠ 1),
      log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤ log m := by
  have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have w774704 : ht (m : F) = log m := by
    have h := w602686 (F := F) (m : ℤ)
    push_cast at h
    rwa [abs_of_nonneg (Nat.cast_nonneg _), max_eq_left (by exact_mod_cast hm)] at h
  refine le_trans ?_ ((w484421 (m : F)).trans w774704.le)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hout (v : HeightOneSpectrum (𝓞 F)) (w573381 : v ∉ w241348 (m : F)) :
      v.valuation F (m : F) = 1 := by
    rw [w172054 hm0] at w573381
    exact not_not.1 w573381
  have h1 : Function.support (fun v : HeightOneSpectrum (𝓞 F) ↦
      ∑ᶠ (_ : v.valuation F (m : F) ≠ 1), log (Ideal.absNorm v.asIdeal)) ⊆ w241348 (m : F) := by
    intro v w573381
    by_contra h
    exact w573381 (by simp [hout v h])
  have h2 : Function.support (fun v : HeightOneSpectrum (𝓞 F) ↦
      ((max 0 (w698702 v (m : F)) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) ⊆
        w241348 (m : F) := by
    intro v w573381
    by_contra h
    exact w573381 (by simp [w698702, hout v h])
  rw [finsum_eq_sum_of_support_subset _ h1, finsum_eq_sum_of_support_subset _ h2]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hN : (0 : ℝ) ≤ log (Ideal.absNorm v.asIdeal) := log_natCast_nonneg _
  rw [finsum_eq_if]
  split_ifs with w573381
  · have h := w154064 v hm0 w573381
    have h' : (1 : ℝ) ≤ ((max 0 (w698702 v (m : F)) : ℤ) : ℝ) := by exact_mod_cast le_max_of_le_right h
    nlinarith
  · positivity

theorem w123997 : w595032 :=
  fun _ _ _ x m hm ↦ ⟨w484421 x, w420697 x, w789346 m hm⟩

end w439130.v262029.v131027
