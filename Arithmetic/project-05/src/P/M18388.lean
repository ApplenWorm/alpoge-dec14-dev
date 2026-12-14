module
public import P.M73293

@[expose] public section

namespace w387988

open NumberField IsDedekindDomain w351061 WithZero

private lemma w675905 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {y : F} (hy : y ≠ 0) (w573381 : v.valuation F y < 1) :
    Real.log (Ideal.absNorm v.asIdeal) ≤ Real.posLog (FinitePlace.mk v y⁻¹) := by
  have h0 : v.valuation F y⁻¹ ≠ 0 := by simpa using hy
  have h1 : 1 < v.valuation F y⁻¹ := by
    rw [map_inv₀]
    exact one_lt_inv₀ (zero_lt_iff.2 (by simpa using hy)) |>.2 w573381
  have h2 : exp 1 ≤ v.valuation F y⁻¹ := by
    rw [← exp_log h0, exp_le_exp]
    have := (lt_log_iff_exp_lt h0).2 (by rwa [exp_zero])
    omega
  have h3 := (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).monotone h2
  rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp)] at h3
  have h4 : (Ideal.absNorm v.asIdeal : NNReal) ≤ WithZeroMulInt.toNNReal
      (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (v.valuation F y⁻¹) := by
    convert h3 using 1
    exact (zpow_one _).symm
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def,
    Real.posLog_apply]
  refine (le_max_right _ _).trans' (Real.log_le_log ?_ (by exact_mod_cast h4))
  exact_mod_cast zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)

theorem w581536 : w024095 := by
  classical
  intro F _ _ y hy
  unfold w166684 ht
  gcongr
  rw [← Height.logHeight₁_inv, NumberField.logHeight₁_eq]
  refine le_add_of_nonneg_of_le
    (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) Real.posLog_nonneg) ?_
  rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  simp only [finsum_eq_if]
  have hle : ∀ v : HeightOneSpectrum (𝓞 F),
      (if v.valuation F y < 1 then Real.log (Ideal.absNorm v.asIdeal) else 0) ≤
        Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v y⁻¹) := fun v => by
    split_ifs with h
    · exact w675905 v hy h
    · exact Real.posLog_nonneg
  have hnn : ∀ v : HeightOneSpectrum (𝓞 F),
      0 ≤ (if v.valuation F y < 1 then Real.log (Ideal.absNorm v.asIdeal) else 0) := fun v => by
    split_ifs
    · exact Real.log_nonneg
        (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le)
    · exact le_rfl
  have hg : Function.HasFiniteSupport fun v : HeightOneSpectrum (𝓞 F) =>
      Real.posLog (FinitePlace.equivHeightOneSpectrum.symm v y⁻¹) := by
    refine ((FinitePlace.hasFiniteMulSupport (inv_ne_zero hy)).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset fun v w573381 h => ?_
    exact (Function.mem_support.1 w573381) (by simp only at h; rw [h, Real.posLog_one])
  exact finsum_le_finsum
    (hg.subset fun v w573381 => (((hnn v).lt_of_ne' w573381).trans_le (hle v)).ne') hg hle

end w387988
