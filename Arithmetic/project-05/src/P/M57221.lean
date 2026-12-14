module
public import P.M38485

@[expose] public section

noncomputable section

namespace w387988

open NumberField IsDedekindDomain Real Module Polynomial w351061

private lemma w848680 (v : HeightOneSpectrum (𝓞 ℚ)) (m : ℤ) : v.valuation ℚ (m : ℚ) ≤ 1 := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ) m]
  exact v.valuation_le_one _

private lemma w054670 (v : HeightOneSpectrum (𝓞 ℚ)) (m : ℤ) :
    v.valuation ℚ (m : ℚ) < 1 ↔ (m : 𝓞 ℚ) ∈ v.asIdeal := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ) m]
  exact v.valuation_lt_one_iff_mem _

private lemma w215682 {p : ℕ} (hp : p.Prime) :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), (p : 𝓞 ℚ) ∈ v.asIdeal ∧ Ideal.absNorm v.asIdeal = p := by
  have hI : Ideal.absNorm (Ideal.span {(p : 𝓞 ℚ)}) = p := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  have w713276 : Ideal.span {(p : 𝓞 ℚ)} ≠ ⊤ := fun h => hp.one_lt.ne' (by rw [← hI, h, Ideal.absNorm_top])
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ w713276
  have hdvd : Ideal.absNorm M ∣ p := hI ▸ Ideal.absNorm_dvd_absNorm_of_le hle
  have hM1 : Ideal.absNorm M ≠ 1 := fun h => hM.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  have hMp : Ideal.absNorm M = p := ((Nat.dvd_prime hp).1 hdvd).resolve_left hM1
  have w646646 : M ≠ ⊥ := fun h => hp.ne_zero (by rw [← hMp, h, Ideal.absNorm_bot])
  exact ⟨⟨M, hM.isPrime, w646646⟩, hle (Ideal.mem_span_singleton_self _), hMp⟩

private lemma w326299 {y : ℚ} (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    log (w856042 (y.num * y.den * (y.num - y.den)).natAbs) ≤ w647290 y := by
  classical
  set m := (y.num * (y.den : ℤ) * (y.num - y.den)).natAbs with hm
  set S : Set (HeightOneSpectrum (𝓞 ℚ)) := {v | v.valuation ℚ y ≠ 1 ∨ v.valuation ℚ (y - 1) ≠ 1} with hS
  have hfin : S.Finite := by
    refine (((w949976 hy0).union (w843610 y)).union
      ((w949976 (sub_ne_zero.2 hy1)).union
        (w843610 (y - 1)))).subset fun v w573381 => ?_
    rcases w573381 with h | h
    · exact Or.inl (lt_or_gt_of_ne h)
    · exact Or.inr (lt_or_gt_of_ne h)
  have hcop : IsCoprime y.num (y.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 y.reduced
  have hmem : ∀ p ∈ m.primeFactors, ∃ v ∈ hfin.toFinset, Ideal.absNorm v.asIdeal = p := by
    intro p hp
    obtain ⟨v, w710571, hvp⟩ := w215682 (Nat.prime_of_mem_primeFactors hp)
    refine ⟨v, hfin.mem_toFinset.2 ?_, hvp⟩
    by_contra w573381
    simp only [hS, Set.mem_ofPred_eq, not_or, not_not] at w573381
    obtain ⟨c, hc⟩ := Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp)
    have w495259 : ((y.num * y.den * (y.num - y.den) : ℤ) : 𝓞 ℚ) ∈ v.asIdeal := by
      rw [hc, Int.cast_mul, Int.cast_natCast]
      exact v.asIdeal.mul_mem_right _ w710571
    have h1 := (w054670 v _).2 w495259
    have hnum : (y.num : ℚ) = y * ((y.den : ℤ) : ℚ) := by rw [Int.cast_natCast, Rat.mul_den_eq_num]
    have e : ((y.num * y.den * (y.num - y.den) : ℤ) : ℚ) = y * (y - 1) * ((y.den : ℤ) : ℚ) ^ 3 := by
      rw [Int.cast_mul, Int.cast_mul, Int.cast_sub, hnum]
      ring
    rw [e, map_mul, map_mul, map_pow, w573381.1, w573381.2, one_mul, one_mul] at h1
    have hden : v.valuation ℚ ((y.den : ℤ) : ℚ) < 1 := by
      by_contra h
      have h' := le_antisymm (w848680 v _) (not_lt.1 h)
      rw [h', one_pow] at h1
      exact lt_irrefl _ h1
    have w814693 : v.valuation ℚ (y.num : ℚ) < 1 := by
      rw [hnum, map_mul, w573381.1, one_mul]
      exact hden
    obtain ⟨u, w, huw⟩ := hcop
    have w261428 : ((u * y.num + w * y.den : ℤ) : 𝓞 ℚ) ∈ v.asIdeal := by
      rw [Int.cast_add, Int.cast_mul, Int.cast_mul]
      exact add_mem (v.asIdeal.mul_mem_left _ ((w054670 v _).1 w814693))
        (v.asIdeal.mul_mem_left _ ((w054670 v _).1 hden))
    rw [huw, Int.cast_one] at w261428
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 w261428)
  have hsum : w647290 y = ∑ v ∈ hfin.toFinset, log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [w647290, Module.finrank_self, Nat.cast_one, div_one]
    change (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ)) = _
    exact finsum_mem_eq_finite_toFinset_sum _ hfin
  have w062432 : log (w856042 m : ℝ) = ∑ p ∈ m.primeFactors, log (p : ℝ) := by
    rw [w856042, Nat.cast_prod, Real.log_prod fun p hp => ?_]
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [w062432, hsum]
  calc ∑ p ∈ m.primeFactors, log (p : ℝ)
      ≤ ∑ p ∈ hfin.toFinset.image (fun v => Ideal.absNorm v.asIdeal), log (p : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => log_natCast_nonneg p
        obtain ⟨v, w573381, rfl⟩ := hmem p hp
        exact Finset.mem_image_of_mem _ w573381
    _ ≤ ∑ v ∈ hfin.toFinset, log (Ideal.absNorm v.asIdeal : ℝ) :=
        Finset.sum_image_le_of_nonneg fun p _ => log_natCast_nonneg p

private lemma w283554 {a b : ℤ} (hb : 0 < b) (hab : IsCoprime a b) (ha : a ≠ 0) (w713276 : a ≠ b) :
    ∃ x z : ℕ, 0 < x ∧ 0 < z ∧ x.Coprime z ∧ max a.natAbs b.natAbs ≤ x + z ∧
      x * z * (x + z) = (a * b * (a - b)).natAbs := by
  obtain ⟨u, w, huw⟩ := hab
  rcases lt_trichotomy a 0 with h | h | h
  · obtain ⟨x, rfl⟩ : ∃ x : ℕ, a = -(x : ℤ) := ⟨a.natAbs, by omega⟩
    obtain ⟨z, rfl⟩ : ∃ z : ℕ, b = z := ⟨b.natAbs, by omega⟩
    refine ⟨x, z, by omega, by omega, Nat.isCoprime_iff_coprime.1 ⟨-u, w, by linear_combination huw⟩, by omega, ?_⟩
    rw [show -(x : ℤ) * z * (-(x : ℤ) - z) = ((x * z * (x + z) : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
  · exact absurd h ha
  · rcases lt_or_gt_of_ne w713276 with h' | h'
    · obtain ⟨x, rfl⟩ : ∃ x : ℕ, a = x := ⟨a.natAbs, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z : ℕ, b = x + z := ⟨(b - x).natAbs, by omega⟩
      refine ⟨x, z, by omega, by omega, Nat.isCoprime_iff_coprime.1 ⟨u + w, w, by linear_combination huw⟩,
        by omega, ?_⟩
      rw [show (x : ℤ) * (x + z) * (x - (x + z)) = -((x * z * (x + z) : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_neg, Int.natAbs_natCast]
    · obtain ⟨x, rfl⟩ : ∃ x : ℕ, b = x := ⟨b.natAbs, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z : ℕ, a = x + z := ⟨(a - x).natAbs, by omega⟩
      refine ⟨x, z, by omega, by omega, Nat.isCoprime_iff_coprime.1 ⟨u + w, u, by linear_combination huw⟩,
        by omega, ?_⟩
      rw [show ((x : ℤ) + z) * x * (x + z - x) = ((x * z * (x + z) : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_natCast]

theorem w744114 {δ : ℝ} {K : ℕ} (hδ : 0 ≤ δ) (hK : w481361 δ K) : w643302 ℚ δ (log ((K : ℝ) + 1)) := by
  intro y hy0 hy1
  have hcop : IsCoprime y.num (y.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 y.reduced
  have w713276 : y.num ≠ y.den := fun h => hy1 (by
    rw [← Rat.num_div_den y, h, Int.cast_natCast, div_self (Nat.cast_ne_zero.2 y.den_nz)])
  obtain ⟨x, z, hx, hz, hxz, hmax, w728137⟩ :=
    w283554 (Int.natCast_pos.2 y.den_pos) hcop (Rat.num_ne_zero.2 hy0) w713276
  have hw := hK x z (x + z) hx hz hxz rfl
  rw [w728137] at hw
  have w062432 := w326299 hy0 hy1
  set R : ℕ := w856042 (y.num * y.den * (y.num - y.den)).natAbs with hR
  have w221876 : (0 : ℝ) < R := by
    rw [hR, w856042, Nat.cast_prod]
    exact Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have w774704 : ht y ≤ log ((x + z : ℕ) : ℝ) := by
    rw [ht, Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max]
    refine Real.log_le_log (Nat.cast_pos.2 (lt_of_lt_of_le y.den_pos (le_max_right _ _))) ?_
    rw [Int.natAbs_natCast] at hmax
    exact_mod_cast hmax
  have h1 : log ((x + z : ℕ) : ℝ) ≤ log (((K : ℝ) + 1) * (R : ℝ) ^ (1 + δ)) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < x + z))
      (hw.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  rw [Real.log_mul hK1.ne' (by positivity), Real.log_rpow w221876] at h1
  have hl : 0 ≤ log ((K : ℝ) + 1) := Real.log_nonneg (by linarith [K.cast_nonneg (α := ℝ)])
  nlinarith [mul_le_mul_of_nonneg_left w062432 (by linarith : (0 : ℝ) ≤ 1 + δ), mul_nonneg hδ hl]

end w387988
