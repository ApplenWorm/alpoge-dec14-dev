module

public import P.M73293

@[expose] public section

namespace w387988

open NumberField IsDedekindDomain Height WithZeroMulInt

variable {F : Type} [Field F] [NumberField F]

private theorem w172013 {y : F} (hy₀ : y ≠ 0)
    {v : HeightOneSpectrum (𝓞 F)} (w573381 : v.valuation F y ≤ WithZero.exp (-2)) :
    2 * Real.log (Ideal.absNorm v.asIdeal) ≤ Real.posLog (FinitePlace.mk v y⁻¹) := by
  have hN := HeightOneSpectrum.one_lt_absNorm_nnreal v
  have hy := (toNNReal_strictMono hN).monotone w573381
  rw [toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.toAdd_unzero_eq_log,
    WithZero.log_exp] at hy
  have hpos := toNNReal_pos hN.ne_bot ((v.valuation F).ne_zero_iff.mpr hy₀)
  have hle : ((Ideal.absNorm v.asIdeal : ℝ) ^ 2) ≤ FinitePlace.mk v y⁻¹ := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', map_inv₀, map_inv₀, NNReal.coe_inv]
    have := inv_anti₀ (NNReal.coe_pos.mpr hpos) (NNReal.coe_le_coe.mpr hy)
    simpa using this
  have w463900 := Real.log_le_log
    (pow_pos (Nat.cast_pos.mpr (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))) 2) hle
  rw [Real.log_pow, Nat.cast_ofNat] at w463900
  exact w463900.trans (le_max_right _ _)

private theorem w247595 (y : F) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F), Real.posLog (FinitePlace.mk v y⁻¹) ≤ logHeight₁ y := by
  calc _ = ∑ᶠ w : FinitePlace F, Real.posLog (w y⁻¹) :=
        finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
    _ ≤ logHeight₁ y := by
      rw [← logHeight₁_inv, NumberField.logHeight₁_eq]
      exact le_add_of_nonneg_left
        (Finset.sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)

theorem w595545 : w376146 := by
  intro F _ _ y hy
  set g : HeightOneSpectrum (𝓞 F) → ℝ := fun v ↦ Real.posLog (FinitePlace.mk v y⁻¹)
  set f : HeightOneSpectrum (𝓞 F) → ℝ := fun v ↦
    2 * ∑ᶠ (_ : v.valuation F y ≤ WithZero.exp (-2)), Real.log (Ideal.absNorm v.asIdeal)
  have hfg (v) : f v ≤ g v := by
    simp only [f, g, finsum_eq_if]
    split_ifs with w573381
    · exact w172013 hy w573381
    · simpa using Real.posLog_nonneg
  have hf (v) : 0 ≤ f v := mul_nonneg zero_le_two <| finsum_nonneg fun _ ↦
    Real.log_nonneg (Nat.one_le_cast.mpr (HeightOneSpectrum.one_lt_absNorm v).le)
  have hg : g.HasFiniteSupport := by
    refine ((FinitePlace.hasFiniteMulSupport (inv_ne_zero hy)).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset fun v w573381 h ↦ w573381 ?_
    change Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v y⁻¹) = 0
    rw [show FinitePlace.equivHeightOneSpectrum.symm v y⁻¹ = 1 from h, Real.posLog_one]
  have hS : 2 * ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F y ≤ WithZero.exp (-2)),
      Real.log (Ideal.absNorm v.asIdeal) ≤ logHeight₁ y := by
    rw [mul_finsum]
    refine (finsum_le_finsum (hg.subset fun v w573381 ↦ ?_) hg hfg).trans
      (w247595 y)
    exact ((hf v).lt_of_ne (Ne.symm w573381)).trans_le (hfg v) |>.ne'
  have hd : (0 : ℝ) ≤ Module.finrank ℚ F := Nat.cast_nonneg _
  rw [w282313, w351061.ht, div_div, mul_comm, ← div_div]
  gcongr
  linarith

end w387988
