module
public import P.M87300

@[expose] public section

noncomputable section
namespace w439130.V.w564828.v786994
open NumberField

private lemma w301619 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal = Ideal.span {((Rat.HeightOneSpectrum.natGenerator v : ℕ) : 𝓞 ℚ)} := by
  ext x
  rw [Ideal.mem_span_singleton,
    ← Ideal.apply_mem_of_equiv_iff (I := v.asIdeal) (f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)),
    ← Rat.HeightOneSpectrum.span_natGenerator, Ideal.mem_span_singleton,
    ← map_dvd_iff (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)), map_natCast]

private lemma v622188 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.absNorm v.asIdeal = Rat.HeightOneSpectrum.natGenerator v := by
  rw [w301619, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]

private lemma w368048 (w : FinitePlace ℚ) :
    w (Rat.HeightOneSpectrum.natGenerator w.maximalIdeal : ℚ) =
      ((Rat.HeightOneSpectrum.natGenerator w.maximalIdeal : ℕ) : ℝ)⁻¹ := by
  have hp := Rat.HeightOneSpectrum.prime_natGenerator w.maximalIdeal
  have w713276 : ((Rat.HeightOneSpectrum.natGenerator w.maximalIdeal : ℕ) : 𝓞 ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 hp.ne_zero
  rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ), ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding_int,
    IsDedekindDomain.HeightOneSpectrum.intValuation_singleton _ w713276 (w301619 _),
    WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
  simp [v622188, WithZero.toAdd_unzero_eq_log]

private lemma w274406 (w : FinitePlace ℚ) {q : ℕ} (hq : q.Prime)
    (w713276 : q ≠ Rat.HeightOneSpectrum.natGenerator w.maximalIdeal) : w (q : ℚ) = 1 := by
  rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ), ← FinitePlace.norm_embedding_eq, FinitePlace.norm_eq_one_iff_notMem,
    w301619, Ideal.mem_span_singleton]
  intro h
  have h' := map_dvd (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) h
  rw [map_natCast, map_natCast, Int.natCast_dvd_natCast] at h'
  exact w713276 ((Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.prime_natGenerator _) hq).1 h').symm

private lemma w571331 (w : FinitePlace ℚ) (n : ℕ) :
    w (n : ℚ) = (padicNorm (Rat.HeightOneSpectrum.natGenerator w.maximalIdeal) n : ℝ) := by
  have := Fact.mk (Rat.HeightOneSpectrum.prime_natGenerator w.maximalIdeal)
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime q hq =>
    have hq' : q.Prime := hq
    by_cases h : q = Rat.HeightOneSpectrum.natGenerator w.maximalIdeal
    · rw [h, w368048, padicNorm.padicNorm_p_of_prime]
      push_cast
      rfl
    · have := Fact.mk hq'
      rw [w274406 w hq' h, padicNorm.padicNorm_of_prime_of_ne (Ne.symm h)]
      simp
  | mul a b ha hb => simp only [Nat.cast_mul, map_mul, padicNorm.mul, Rat.cast_mul, ha, hb]

private lemma v938846 (w : FinitePlace ℚ) (x : ℚ) :
    w x = (padicNorm (Rat.HeightOneSpectrum.natGenerator w.maximalIdeal) x : ℝ) := by
  have := Fact.mk (Rat.HeightOneSpectrum.prime_natGenerator w.maximalIdeal)
  have hint (m : ℤ) : w (m : ℚ) = (padicNorm (Rat.HeightOneSpectrum.natGenerator w.maximalIdeal) m : ℝ) := by
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · simpa only [Int.cast_natCast] using w571331 w n
    · simpa only [Int.cast_neg, Int.cast_natCast, map_neg_eq_map, padicNorm.neg] using w571331 w n
  rw [← Rat.num_div_den x, map_div₀, padicNorm.div, Rat.cast_div, hint, w571331]

theorem w745143 : w416564 :=
  ⟨FinitePlace.equivHeightOneSpectrum.trans Rat.HeightOneSpectrum.primesEquiv,
    fun w => ⟨v622188 w.maximalIdeal, fun x => v938846 w x⟩⟩

end w439130.V.w564828.v786994
