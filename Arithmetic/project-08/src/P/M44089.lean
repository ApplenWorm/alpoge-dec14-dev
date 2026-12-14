module
public import P.M67035

@[expose] public section

noncomputable section

namespace w439130.w290523.w945044

open IsDedekindDomain NumberField

namespace w526365

variable {F : Type} [Field F] [NumberField F]

theorem w134930 (v : HeightOneSpectrum (𝓞 F)) {r : 𝓞 F} (hr : r ≠ 0) :
    w387988.w698702 v (algebraMap (𝓞 F) F r) =
      (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r})).factors := by
  unfold w387988.w698702
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_if_neg v hr,
    WithZero.log_exp, neg_neg]

theorem w585164 (v : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime)
    (w573381 : v.valuation F (p : F) < 1) : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hmem : ((p : ℤ) : 𝓞 F) ∈ v.asIdeal := by
    have h := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) v (p : 𝓞 F)).1
      (by simpa using w573381)
    simpa using h
  exact (Ideal.liesOver_span_iff v.isPrime.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr hmem

end w526365

open w526365 in
theorem w296757 : w526365 := by
  intro F _ _ v p hp w573381
  have w953168 := w585164 v hp w573381
  have hp0 : (p : 𝓞 F) ≠ 0 := by exact_mod_cast hp.ne_zero
  have w477261 : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero
  have w428092 : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 F)) = Ideal.span {(p : 𝓞 F)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have w675870 : (p : F) = algebraMap (𝓞 F) F (p : 𝓞 F) := by simp
  rw [w675870, w134930 v hp0, ← Ideal.ramificationIdx'_eq_ramificationIdx _ _ w477261,
    Ideal.IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count (by rw [w428092]; simpa [Ideal.span_singleton_eq_bot] using hp0) v.isPrime v.ne_bot,
    w428092, Ideal.count_associates_factors_eq ?_ v.isPrime v.ne_bot]
  · simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hp0

end w439130.w290523.w945044
