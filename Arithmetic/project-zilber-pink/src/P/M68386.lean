import P.M67198

noncomputable section
namespace w439130.w906888
open w357961 NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private lemma w154985 (P : Nat.Primes) :
    ((P : ℕ) : ℤ) ^ (∑ q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽),
      q.inertiaDeg ℤ * (q.ramificationIdx ℤ - 1)) ∣ discr 𝔽 := by
  set p : Ideal ℤ := Ideal.span {((P : ℕ) : ℤ)} with w218842
  have hp0 : p ≠ ⊥ := by simpa [w218842] using P.2.ne_zero
  have w271331 : p.IsMaximal :=
    (Ideal.span_singleton_prime (by simpa using P.2.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp P.2) |>.isMaximal hp0
  have hmem : ∀ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q.IsPrime ∧ q.LiesOver p :=
    fun q hq => (IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 𝔽)).mp hq
  have w713276 : ∀ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q ≠ ⊥ := fun q hq => by
    obtain ⟨_, _⟩ := hmem q hq
    exact Ideal.ne_bot_of_liesOver_of_ne_bot hp0 q
  have hmax : ∀ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q.IsMaximal := fun q hq =>
    (hmem q hq).1.isMaximal (w713276 q hq)
  have hdvd : ∏ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽), q ^ (q.ramificationIdx ℤ - 1) ∣
      differentIdeal ℤ (𝓞 𝔽) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a ha b hb hab
      have := hmax a ha
      have := hmax b hb
      exact (Ideal.isCoprime_of_isMaximal hab).pow
    · intro q hq
      obtain ⟨_, _⟩ := hmem q hq
      refine pow_sub_one_dvd_differentIdeal ℤ q _ hp0 ?_
      rw [Ideal.dvd_iff_le, ← Ideal.ramificationIdx'_eq_ramificationIdx p q hp0]
      exact Ideal.le_pow_ramificationIdx'
  have hnorm := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
  rw [NumberField.absNorm_differentIdeal 𝔽 (𝓞 𝔽), map_prod] at hnorm
  rw [Finset.prod_congr rfl (g := fun q => (P : ℕ) ^ (q.inertiaDeg ℤ * (q.ramificationIdx ℤ - 1)))
    (fun q hq => by
      obtain ⟨_, hlo⟩ := hmem q hq
      have : q.LiesOver (Ideal.span {(((P : ℕ) : ℕ) : ℤ)}) := hlo
      rw [map_pow, ← Ideal.pow_inertiaDeg (P : ℕ) q, ← pow_mul]),
    Finset.prod_pow_eq_pow_sum] at hnorm
  exact_mod_cast Int.natCast_dvd.mpr hnorm

theorem w974569 (P : Nat.Primes) :
    ∑ q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((P : ℕ) : ℤ)}) (𝓞 𝔽),
      (if q.ramificationIdx ℤ = 1 then 0 else q.ramificationIdx ℤ * q.inertiaDeg ℤ) ≤ 2 * padicValInt P (discr 𝔽) := by
  set p : Ideal ℤ := Ideal.span {((P : ℕ) : ℤ)} with w218842
  have hp0 : p ≠ ⊥ := by simpa [w218842] using P.2.ne_zero
  have w271331 : p.IsMaximal :=
    (Ideal.span_singleton_prime (by simpa using P.2.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp P.2) |>.isMaximal hp0
  have hpS : p.map (algebraMap ℤ (𝓞 𝔽)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hp0
  have w107972 : ∑ q ∈ IsDedekindDomain.primesOverFinset p (𝓞 𝔽),
      q.inertiaDeg ℤ * (q.ramificationIdx ℤ - 1) ≤ padicValInt P (discr 𝔽) := by
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    exact ((padicValInt_dvd_iff _ _).mp (w154985 P)).resolve_left
      (NumberField.discr_ne_zero 𝔽)
  refine le_trans (Finset.sum_le_sum fun q hq => ?_) ((Finset.mul_sum _ _ _).symm.le.trans
    (Nat.mul_le_mul_left 2 w107972))
  have : q.LiesOver p := ((IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 𝔽)).mp hq).2
  have he : q.ramificationIdx ℤ ≠ 0 := by
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_factors_count p q hpS]
    exact (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hq)).ne'
  generalize q.ramificationIdx ℤ = e at *
  split_ifs with h
  · exact Nat.zero_le _
  · obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega]
    nlinarith [Nat.zero_le (k * q.inertiaDeg ℤ)]

end w439130.w906888
