module
public import P.M46178

@[expose] public section

namespace w387988.w533159

open NumberField IsDedekindDomain w351061

variable {F : Type} [Field F] [NumberField F]

private lemma w905442 (v : HeightOneSpectrum (𝓞 F)) (y : F) :
    Real.posLog (FinitePlace.mk v y) =
      (w725331 v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
  rcases eq_or_ne y 0 with rfl | hy
  · simp [w725331]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, v.valuation F y = WithZero.exp k :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hy)).symm⟩
  have hL : 0 < Real.log (Ideal.absNorm v.asIdeal) := Real.log_pos <| by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  rw [hk, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, w725331, hk,
    WithZero.log_exp]
  simp only [WithZero.exp, WithZero.unzero_coe, toAdd_ofAdd, NNReal.coe_zpow, NNReal.coe_natCast]
  rw [Real.posLog, Real.log_zpow]
  rcases le_or_gt 0 k with w532320 | w532320
  · rw [max_eq_right (mul_nonneg (by exact_mod_cast w532320) hL.le)]
    have w999132 : ((k.toNat : ℕ) : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg w532320
    rw [w999132]
  · rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast w532320.le) hL.le),
      Int.toNat_eq_zero.2 w532320.le]
    simp

private lemma w840694 (y : F) : w177803 y ≤ ht y := by
  unfold w177803 ht
  gcongr
  rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum, NumberField.logHeight₁_eq]
  have h : ∀ w : FinitePlace F,
      (w725331 (FinitePlace.equivHeightOneSpectrum w) y : ℝ) *
        Real.log (Ideal.absNorm (FinitePlace.equivHeightOneSpectrum w).asIdeal) =
        Real.posLog (w y) := fun w ↦ by
    rw [← w905442]
    simp [FinitePlace.equivHeightOneSpectrum, FinitePlace.mk_maximalIdeal]
  simp_rw [h]
  exact le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)

private lemma w726096 (y : F) : w429849 y = w177803 y⁻¹ := by
  simp [w429849, w177803, w831729, w725331, map_inv₀, WithZero.log_inv]

theorem w838943 : w321280 := by
  intro F _ _ y
  refine ⟨w840694 y, fun _ ↦ ?_⟩
  rw [w726096, ← (by simp [ht, Height.logHeight₁_inv] : ht y⁻¹ = ht y)]
  exact w840694 y⁻¹

end w387988.w533159
