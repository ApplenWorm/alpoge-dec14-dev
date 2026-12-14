module
public import P.M43139

@[expose] public section

namespace w387988

open IsDedekindDomain NumberField WeierstrassCurve Module

private theorem v184600 {F : Type} [Field F] [NumberField F] (p : ℕ) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) = p ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 F)) p, Algebra.norm_algebraMap,
    RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]

private theorem w444902 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime) (w710571 : (p : 𝓞 F) ∈ v.asIdeal) :
    ¬ v.asIdeal ^ (finrank ℚ F + 1) ∣ Ideal.span {(p : 𝓞 F)} := by
  intro hdvd
  have h1 : Ideal.absNorm v.asIdeal ∣ p ^ finrank ℚ F := by
    rw [← v184600]
    exact map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.mpr w710571)
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp h1
  have w532320 : k ≠ 0 := by
    rintro rfl
    exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp (by simpa using hk))
  have h2 := map_dvd Ideal.absNorm hdvd
  rw [map_pow, v184600, hk, ← pow_mul, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h2
  have : finrank ℚ F + 1 ≤ k * (finrank ℚ F + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero w532320)
  omega

theorem w297781 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime) (w710571 : (p : 𝓞 F) ∈ v.asIdeal) :
    1 ≤ w698702 v (p : F) ∧ w698702 v (p : F) ≤ finrank ℚ F := by
  have hp0 : (p : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have w107972 : v.valuation F (p : F) = v.intValuation (p : 𝓞 F) := by
    rw [← v.valuation_of_algebraMap (K := F)]
    simp
  have w713276 : v.intValuation (p : 𝓞 F) ≠ 0 := v.intValuation_ne_zero _ hp0
  have ha : WithZero.exp (WithZero.log (v.intValuation (p : 𝓞 F))) = v.intValuation (p : 𝓞 F) :=
    WithZero.exp_log w713276
  have w472461 : w698702 v (p : F) = -WithZero.log (v.intValuation (p : 𝓞 F)) := by
    rw [w698702, w107972]
  rw [w472461]
  have hle : WithZero.log (v.intValuation (p : 𝓞 F)) ≤ -1 := by
    have h := (v.intValuation_le_pow_iff_mem (p : 𝓞 F) 1).mpr (by simpa using w710571)
    rw [← ha, Nat.cast_one, WithZero.exp_le_exp] at h
    exact h
  have w112245 : -(finrank ℚ F : ℤ) ≤ WithZero.log (v.intValuation (p : 𝓞 F)) := by
    by_contra hlt
    refine w444902 v hp w710571 ((v.intValuation_le_pow_iff_dvd _ _).mp ?_)
    rw [← ha, WithZero.exp_le_exp]
    push_cast
    omega
  constructor <;> omega

end w387988
