module
public import P.M81305

@[expose] public section

namespace w017667

open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

variable (v : HeightOneSpectrum (𝓞 F))

theorem w620968 : w698702 v (0 : F) = 0 := by
  simp [w698702]

theorem w631394 {x : F} (hx : x ≠ 0) : w698702 v x ≠ 0 ↔ v.valuation F x ≠ 1 := by
  have w573381 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold w698702
  rw [ne_eq, neg_eq_zero, not_iff_not]
  constructor
  · intro h
    rw [← WithZero.exp_log w573381, h, WithZero.exp_zero]
  · intro h
    rw [h, WithZero.log_one]

theorem w241310 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w698702 v (x * y) = w698702 v x + w698702 v y := by
  unfold w698702
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy),
    neg_add]

theorem w294002 {n m k : ℕ} (hn : (n : 𝓞 F) ∉ v.asIdeal) (hm : m ∣ n ^ k) :
    w698702 v (m : F) = 0 := by
  have hm' : (m : 𝓞 F) ∉ v.asIdeal := by
    intro h
    have hdvd : (m : 𝓞 F) ∣ (n : 𝓞 F) ^ k := by
      rw [← Nat.cast_pow]
      exact Nat.cast_dvd_cast hm
    exact hn (v.isPrime.mem_of_pow_mem k (Ideal.mem_of_dvd _ hdvd h))
  unfold w698702
  rw [← map_natCast (algebraMap (𝓞 F) F) m, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff.2 hm', WithZero.log_one, neg_zero]

theorem w209615 {n : ℕ} (w143865 : n ≠ 0) (hn : (n : 𝓞 F) ∈ v.asIdeal) :
    1 ≤ w698702 v (n : F) := by
  have w160907 : (n : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 w143865
  have hlt : v.intValuation (n : 𝓞 F) < 1 := (v.intValuation_lt_one_iff_mem _).2 hn
  have w713276 : v.intValuation (n : 𝓞 F) ≠ 0 := v.intValuation_ne_zero _ w160907
  have w463900 : WithZero.log (v.intValuation (n : 𝓞 F)) < 0 :=
    (WithZero.log_lt_iff_lt_exp w713276).2 (by rwa [WithZero.exp_zero])
  unfold w698702
  rw [← map_natCast (algebraMap (𝓞 F) F) n, HeightOneSpectrum.valuation_of_algebraMap]
  omega

theorem w609358 {x : F} (hx : w698702 v x < 0) : w698702 v (x - 1) = w698702 v x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [w698702] at hx
  have w573381 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  have hgt : 1 < v.valuation F x := by
    have h0 : (0 : ℤ) < WithZero.log (v.valuation F x) := by
      unfold w698702 at hx
      omega
    simpa using (WithZero.lt_log_iff_exp_lt w573381).1 h0
  unfold w698702
  rw [Valuation.map_sub_eq_of_lt_left _ (by rwa [map_one])]

theorem w180234 {x : F} (hx : 0 < w698702 v x) : w698702 v (x - 1) = 0 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [w698702] at hx
  have w573381 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  have hlt : v.valuation F x < 1 := by
    have h0 : WithZero.log (v.valuation F x) < (0 : ℤ) := by
      unfold w698702 at hx
      omega
    simpa using (WithZero.log_lt_iff_lt_exp w573381).1 h0
  unfold w698702
  rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one]), map_one, WithZero.log_one,
    neg_zero]

theorem w802712 {x : F} (hx : 0 ≤ w698702 v x) : 0 ≤ w698702 v (x - 1) := by
  have hle : v.valuation F x ≤ 1 := by
    have h0 : WithZero.log (v.valuation F x) ≤ (0 : ℤ) := by
      unfold w698702 at hx
      omega
    simpa using WithZero.le_exp_of_log_le h0
  have hle' : v.valuation F (x - 1) ≤ 1 :=
    Valuation.map_sub_le _ hle (by rw [map_one])
  unfold w698702
  rw [Left.nonneg_neg_iff]
  obtain h | h := eq_or_ne (v.valuation F (x - 1)) 0
  · rw [h, WithZero.log_zero]
  · exact (WithZero.log_le_iff_le_exp h).2 (by simpa using hle')

theorem w342245 {x : F} (hx : x ≠ 0) :
    FinitePlace.mk v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-w698702 v x) := by
  have w573381 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ w573381,
    WithZero.toAdd_unzero_eq_log w573381]
  simp [w698702]

end w017667
