module
public import P.M06402

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma w577733 (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    posLog (FinitePlace.equivHeightOneSpectrum.symm v x) =
      ((max 0 (-w698702 v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [w698702]
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  have w107972 : v.valuation F x = WithZero.exp (-w698702 v x) := by
    rw [w698702, neg_neg, WithZero.exp_log h0]
  have hN : (0 : ℝ) < log (Ideal.absNorm v.asIdeal) :=
    log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding', w107972,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  change posLog (((Ideal.absNorm v.asIdeal : NNReal) ^ (-w698702 v x) : NNReal) : ℝ) = _
  rw [NNReal.coe_zpow, NNReal.coe_natCast]
  change max 0 (log ((Ideal.absNorm v.asIdeal : ℝ) ^ (-w698702 v x))) = _
  rw [log_zpow, Int.cast_max, Int.cast_zero, max_mul_of_nonneg _ _ hN.le, zero_mul]

private lemma w318867 (x : F) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
      ((max 0 (-w698702 v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite := by
  have hfin : (Function.support fun w : FinitePlace F => posLog (w x)).Finite := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw => ?_
    rw [Function.mem_mulSupport]
    intro h1
    exact hw (by simp [h1])
  have h := hfin.preimage (FinitePlace.equivHeightOneSpectrum (K := F)).symm.injective.injOn
  simp_rw [← w577733]
  exact h

private lemma w635681 (x : F) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      ((max 0 (-w698702 v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      ht x := by
  rw [ht, NumberField.logHeight₁_eq,
    ← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  simp_rw [w577733]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg)

theorem w954704 (x : F) {M : ℕ} (hM : 1 ≤ M) :
    w235342 {v : HeightOneSpectrum (𝓞 F) | w698702 v x ≤ -(M : ℤ)} ≤ ht x / M := by
  set S := {v : HeightOneSpectrum (𝓞 F) | w698702 v x ≤ -(M : ℤ)}
  set g : HeightOneSpectrum (𝓞 F) → ℝ :=
    fun v => ((max 0 (-w698702 v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) with hg
  have w931902 : (0 : ℝ) < M := by exact_mod_cast hM
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hN : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
    fun v => log_natCast_nonneg _
  have w890107 : (Function.support g).Finite := w318867 x
  have hg0 : ∀ v, 0 ≤ g v := fun v =>
    mul_nonneg (by exact_mod_cast le_max_left 0 (-w698702 v x)) (hN v)
  have w167635 : ∀ v, S.indicator (fun v => log (Ideal.absNorm v.asIdeal : ℝ)) v ≤
      g v * (M : ℝ)⁻¹ := by
    intro v
    by_cases w573381 : v ∈ S
    · rw [Set.indicator_of_mem w573381, ← div_eq_mul_inv, le_div_iff₀ w931902]
      have hv' : (M : ℤ) ≤ max 0 (-w698702 v x) :=
        le_max_of_le_right (by simp only [S, Set.mem_ofPred_eq] at w573381; omega)
      have hv'' : (M : ℝ) ≤ ((max 0 (-w698702 v x) : ℤ) : ℝ) := by exact_mod_cast hv'
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hv'' (hN v)
    · rw [Set.indicator_of_notMem w573381]
      exact mul_nonneg (hg0 v) (inv_nonneg.mpr w931902.le)
  have hsum : (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ)) ≤
      (∑ᶠ v, g v) * (M : ℝ)⁻¹ := by
    rw [finsum_mem_def, finsum_mul]
    refine finsum_le_finsum ?_ ?_ w167635
    · refine w890107.subset fun v w573381 => ?_
      by_contra h0
      simp only [Function.mem_support, not_not] at h0 w573381
      have := w167635 v
      rw [h0, zero_mul] at this
      exact w573381 (le_antisymm this (Set.indicator_nonneg (fun _ _ => hN _) v))
    · exact (w890107.subset (Function.support_mul_subset_left _ _))
  have w774704 := w635681 x
  unfold w235342
  rw [div_le_div_iff₀ hd w931902]
  rw [div_le_iff₀ hd] at w774704
  rw [← div_eq_mul_inv, le_div_iff₀ w931902] at hsum
  calc (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ)) * M ≤ ∑ᶠ v, g v := hsum
    _ ≤ ht x * finrank ℚ F := w774704

end w387988
