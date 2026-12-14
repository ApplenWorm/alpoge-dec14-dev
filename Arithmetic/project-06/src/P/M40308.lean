module

public import P.M82324

public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module Rat.HeightOneSpectrum

private lemma w194775 (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    (n : 𝓞 ℚ) ∈ v.asIdeal ↔ ((primesEquiv v : ℕ) : ℤ) ∣ n := by
  rw [← Ideal.apply_mem_of_equiv_iff (f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)), map_intCast,
    ← span_natGenerator, Ideal.mem_span_singleton]
  rfl

private lemma w510075 (v : HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.absNorm v.asIdeal = primesEquiv v := by
  set p : ℕ := ↑(primesEquiv v)
  have hp : (p : 𝓞 ℚ) ∈ v.asIdeal := by
    simpa using (w194775 v p).2 dvd_rfl
  have hdvd : Ideal.absNorm v.asIdeal ∣ p := by
    have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hp)
    rwa [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 ℚ)),
      Algebra.norm_algebraMap, RingOfIntegers.rank, finrank_self, pow_one, Int.natAbs_natCast]
      at this
  exact ((primesEquiv v).2.eq_one_or_self_of_dvd _ hdvd).resolve_left
    fun h ↦ v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)

private lemma w635048 {a b : ℤ} (hb : b ≠ 0) (hab : IsCoprime a b)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    1 < v.valuation ℚ ((a : ℚ) / b) ↔ (b : 𝓞 ℚ) ∈ v.asIdeal := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ) a, ← map_intCast (algebraMap (𝓞 ℚ) ℚ) b, map_div₀]
  constructor
  · intro h
    by_contra hbv
    rw [v.valuation_eq_one_iff_notMem.2 hbv, div_one] at h
    exact (h.trans_le (v.valuation_le_one _)).false
  · intro hbv
    have hav : (a : 𝓞 ℚ) ∉ v.asIdeal := fun hav ↦ by
      obtain ⟨u, w, h⟩ := hab.map (Int.castRingHom (𝓞 ℚ))
      refine v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ ?_))
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hav) (Ideal.mul_mem_left _ _ hbv)
    have w055743 : v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ b) ≠ 0 := by simpa using hb
    rw [v.valuation_eq_one_iff_notMem.2 hav, one_div]
    exact one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 w055743, (v.valuation_lt_one_iff_mem _).2 hbv⟩

private lemma w564008 {a b : ℤ} (hb : b ≠ 0) (hab : IsCoprime a b) :
    log (w856042 b.natAbs) ≤ w280357 ((a : ℚ) / b) := by
  set S := {v : HeightOneSpectrum (𝓞 ℚ) | 1 < v.valuation ℚ ((a : ℚ) / b)}
  have hS : S.Finite := by
    refine (Ideal.finite_factors (I := Ideal.span {(b : 𝓞 ℚ)}) ?_).subset fun v w573381 ↦ ?_
    · simpa [Ideal.zero_eq_bot] using hb
    · exact Ideal.dvd_span_singleton.2 ((w635048 hb hab v).1 w573381)
  have hsub : b.natAbs.primeFactors ⊆ hS.toFinset.image fun v ↦ (primesEquiv v : ℕ) := by
    intro p hp
    obtain ⟨v, w573381⟩ :=
      (primesEquiv (R := 𝓞 ℚ)).surjective (⟨p, Nat.prime_of_mem_primeFactors hp⟩ : Nat.Primes)
    have hvp : (primesEquiv v : ℕ) = p := by rw [w573381]
    refine Finset.mem_image.2 ⟨v, ?_, hvp⟩
    rw [Set.Finite.mem_toFinset]
    refine (w635048 hb hab v).2 ((w194775 v b).2 ?_)
    rw [hvp, Int.natCast_dvd]
    exact Nat.dvd_of_mem_primeFactors hp
  rw [w280357, finrank_self, Nat.cast_one, div_one]
  change _ ≤ ∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ)
  rw [finsum_mem_eq_finite_toFinset_sum _ hS, w856042, Nat.cast_prod, log_prod fun p hp ↦ by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero]
  calc ∑ p ∈ b.natAbs.primeFactors, log (p : ℝ)
      ≤ ∑ p ∈ hS.toFinset.image fun v ↦ (primesEquiv v : ℕ), log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ log_natCast_nonneg p
    _ = ∑ v ∈ hS.toFinset, log (Ideal.absNorm v.asIdeal : ℝ) := by
        rw [Finset.sum_image fun v _ w _ h ↦ primesEquiv.injective (Subtype.ext h)]
        simp [w510075]

private lemma w879351 {a b : ℤ} (hb : b ≠ 0) :
    ht ((a : ℚ) / b) ≤ log ((max |a| |b| : ℤ) : ℝ) := by
  set q : ℚ := (a : ℚ) / b with hq
  have hnum : q.num ∣ a := by rw [hq, ← Rat.divInt_eq_div]; exact Rat.num_dvd a hb
  have hden : (q.den : ℤ) ∣ b := by rw [hq, ← Rat.divInt_eq_div]; exact Rat.den_dvd a b
  have hle : ((max q.num.natAbs q.den : ℕ) : ℤ) ≤ max |a| |b| := by
    rw [Nat.cast_max, Int.natCast_natAbs]
    refine max_le_max ?_ (Int.le_of_dvd (abs_pos.2 hb) ((dvd_abs _ _).2 hden))
    rcases eq_or_ne a 0 with rfl | ha
    · simp [hq]
    · exact Int.le_of_dvd (abs_pos.2 ha) ((abs_dvd_abs _ _).2 hnum)
  rw [ht, Rat.logHeight₁_eq_log_max, finrank_self, Nat.cast_one, div_one]
  refine log_le_log (by positivity) ?_
  rw [← Int.cast_natCast]
  exact Int.cast_le.2 hle

theorem w407091 : w192177 := fun _ _ hb hab ↦
  ⟨w564008 hb hab, w879351 hb⟩

end w387988
