module
public import P.M46181

@[expose] public section

noncomputable section

namespace w439130.w203918

open NumberField IsDedekindDomain Real

private theorem w689857 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    FinitePlace.mk v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-w698702 v x) := by
  have w107972 : v.valuation F x ≠ 0 := by simpa using hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', w698702, neg_neg,
    WithZeroMulInt.toNNReal_neg_apply _ w107972]
  push_cast
  congr 1
  obtain ⟨k, hk⟩ : ∃ k : ℤ, WithZero.exp k = v.valuation F x := ⟨_, WithZero.exp_log w107972⟩
  revert w107972
  rw [← hk]
  intro w107972
  rfl

theorem w336708 : w503695 := by
  intro F _ _ v x hx
  have hN : 0 ≤ w370835 v := by
    unfold w370835
    exact Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le)
  rw [w689857 v hx, Real.posLog, Real.log_zpow, max_mul_of_nonneg _ _ hN,
    zero_mul]
  push_cast
  rfl

end w439130.w203918
