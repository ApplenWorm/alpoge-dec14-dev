module
public import P.M95130

@[expose] public section

noncomputable section

namespace w387988

open NumberField IsDedekindDomain Real Module Polynomial w351061

variable {F : Type} [Field F] [NumberField F]

private theorem w276814 {y : F} (hy : y ≠ 0) (v : HeightOneSpectrum (𝓞 F))
    (w573381 : v.valuation F y < 1) :
    (Ideal.absNorm v.asIdeal : ℝ) ≤ ‖FinitePlace.embedding v y⁻¹‖ := by
  rw [FinitePlace.norm_embedding', map_inv₀]
  have hx0 : v.valuation F y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have w416328 : (v.valuation F y)⁻¹ ≠ 0 := inv_ne_zero hx0
  have hx1 : 1 < (v.valuation F y)⁻¹ := (one_lt_inv₀ (zero_lt_iff.2 hx0)).2 w573381
  rw [WithZeroMulInt.toNNReal_neg_apply _ w416328]
  have hk : 1 ≤ (WithZero.unzero w416328).toAdd := by
    have h1 : (1 : Multiplicative ℤ) < WithZero.unzero w416328 := by
      rw [← WithZero.coe_lt_coe, WithZero.coe_unzero]
      exact hx1
    exact h1
  have hN : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
    exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le
  push_cast
  simpa using zpow_le_zpow_right₀ hN hk

private theorem w675905 {y : F} (hy : y ≠ 0) (v : HeightOneSpectrum (𝓞 F))
    (w573381 : v.valuation F y < 1) :
    log (Ideal.absNorm v.asIdeal) ≤ log⁺ ‖FinitePlace.embedding v y⁻¹‖ := by
  have hN : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
    exact_mod_cast zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)
  exact (log_le_log hN (w276814 hy v w573381)).trans (le_max_right _ _)

theorem w414061 : w024095 := by
  intro F _ _ y hy
  classical
  unfold w166684 ht
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  refine div_le_div_of_nonneg_right ?_ hd.le
  rw [← Height.logHeight₁_inv, NumberField.logHeight₁_eq]
  refine le_add_of_nonneg_of_le
    (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) ?_
  rw [← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := F)).symm]
  simp_rw [FinitePlace.equivHeightOneSpectrum_symm_apply]
  have hg : (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
      log⁺ ‖FinitePlace.embedding v y⁻¹‖).Finite := by
    refine ((FinitePlace.hasFiniteMulSupport (inv_ne_zero hy)).preimage
      (FinitePlace.equivHeightOneSpectrum (K := F)).symm.injective.injOn).subset fun v w573381 h => ?_
    exact w573381 (by simp [FinitePlace.equivHeightOneSpectrum_symm_apply] at h; simp [h])
  have key : ∀ v : HeightOneSpectrum (𝓞 F), (∑ᶠ (_ : v.valuation F y < 1), log (Ideal.absNorm v.asIdeal)) ≤
      log⁺ ‖FinitePlace.embedding v y⁻¹‖ := fun v => by
    rw [finsum_eq_if]
    split_ifs with w573381
    · exact w675905 hy v w573381
    · exact posLog_nonneg
  refine finsum_le_finsum (hg.subset fun v w573381 => ?_) hg key
  have hv' : v.valuation F y < 1 := by
    by_contra h
    exact w573381 (by simp [finsum_eq_if, h])
  have hN : 0 < log (Ideal.absNorm v.asIdeal) := by
    exact log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
  exact (hN.trans_le (w675905 hy v hv')).ne'

end w387988
