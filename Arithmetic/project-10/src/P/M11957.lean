module

public import P.M82324

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real

variable {F : Type} [Field F] [NumberField F]

private theorem w305458 (v : HeightOneSpectrum (𝓞 F)) : w698702 v (0 : F) = 0 := by
  simp [w698702]

private theorem w841836 (v : HeightOneSpectrum (𝓞 F)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
  log_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

private theorem w934740 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    ‖FinitePlace.embedding v x‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-w698702 v x) := by
  obtain ⟨a, ha⟩ : ∃ a, v.valuation F x = WithZero.exp a :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx)).symm⟩
  rw [FinitePlace.norm_embedding', ha, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp only [w698702, ha, WithZero.log_exp, neg_neg]
  rfl

private theorem w756443 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    log ‖FinitePlace.embedding v x‖ = -((w698702 v x : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
  rw [w934740 v hx, log_zpow]
  push_cast
  ring

private theorem w554818 (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    log⁺ ‖FinitePlace.embedding v x‖ =
      max (-(w698702 v x : ℝ)) 0 * log (Ideal.absNorm v.asIdeal) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [w305458]
  rw [posLog, w756443 v hx, max_mul_of_nonneg _ _ (w841836 v).le, zero_mul,
    max_comm, neg_mul]

private theorem w629460 (f : ℝ → ℝ) (x : F) :
    ∑ᶠ w : FinitePlace F, f (w x) =
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), f ‖FinitePlace.embedding v x‖ :=
  (finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm).symm

private theorem w097252 (g : InfinitePlace F → ℝ) :
    ∑ w : InfinitePlace F, w.mult * g w = ∑ σ : F →+* ℂ, g (InfinitePlace.mk σ) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2], Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

private theorem w218143 {x : F} (hx : x ≠ 0) :
    ∑ᶠ w : FinitePlace F, log (w x) = -log |(Algebra.norm ℚ x : ℝ)| := by
  rw [← log_finprod fun w => FinitePlace.pos_iff.mpr hx, FinitePlace.prod_eq_inv_abs_norm hx]
  push_cast
  exact log_inv _

private theorem w117754 {x : F} (hx : x ≠ 0) :
    ∑ σ : F →+* ℂ, log ‖σ x‖ = log |(Algebra.norm ℚ x : ℝ)| := by
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm,
    log_prod fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne']
  simp only [log_pow, w097252 fun w => log (w x), InfinitePlace.apply]

theorem w145659 : w043450 := by
  intro F _ _ x
  refine ⟨?_, fun hx => ?_, ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · simp [w305458]
    refine ((FinitePlace.hasFiniteMulSupport hx).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset fun v w573381 => ?_
    change ‖FinitePlace.embedding v x‖ ≠ 1
    rw [w934740 v hx, Ne, zpow_eq_one_iff_right₀ (by positivity)
      (mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne'), neg_eq_zero]
    exact w573381
  · have h := w218143 hx
    rw [w629460 log x, finsum_congr fun v => w756443 v hx,
      finsum_neg_distrib, neg_inj] at h
    rw [h, w117754 hx]
  · rw [NumberField.logHeight₁_eq, w629460 posLog x,
      w097252 fun w => log⁺ (w x), add_comm,
      finsum_congr (w554818 · x)]
    simp only [InfinitePlace.apply, posLog_eq_log_max_one (norm_nonneg _)]

end w387988
