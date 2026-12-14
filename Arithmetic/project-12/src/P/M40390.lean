import P.M03121
import P.M03032

namespace w439130.v817492
open Classical w439130.w559789 w439130.w559789.w451509 NumberField IsDedekindDomain Height Rat.HeightOneSpectrum

theorem w812782 (v : HeightOneSpectrum (𝓞 ℚ)) : v.asIdeal = Ideal.span {(natGenerator v : 𝓞 ℚ)} := by
  ext x
  rw [← Ideal.apply_mem_of_equiv_iff (f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)), ← span_natGenerator,
    Ideal.mem_span_singleton, Ideal.mem_span_singleton, ← map_dvd_iff (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)),
    map_natCast]

theorem w005303 (v : HeightOneSpectrum (𝓞 ℚ)) (z : ℤ) (n : ℕ) :
    v.valuation ℚ z ≤ WithZero.exp (-(n : ℤ)) ↔ (natGenerator v : ℤ) ^ n ∣ z := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ)]
  refine (v.valuation_of_algebraMap (K := ℚ) (z : 𝓞 ℚ) ▸ v.intValuation_le_pow_iff_mem z n).trans ?_
  rw [w812782, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    ← map_dvd_iff (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)), map_pow, map_natCast, map_intCast, Int.cast_id]

theorem v708517 {P : HeightOneSpectrum (𝓞 ℚ) → Prop} {T : Finset ℕ} (hT : ∀ l ∈ T, l ≠ 0)
    (key : ∀ v, P v → natGenerator v ∈ T) : Field.v655071 P ≤ Real.log (T.prod id : ℕ) := by
  have inj : Function.Injective (natGenerator (R := 𝓞 ℚ)) := fun v w h =>
    HeightOneSpectrum.ext (by rw [w812782 v, w812782 w, h])
  have fin : {v | P v}.Finite := (T.finite_toSet.preimage inj.injOn).subset key
  have e : Field.v655071 P = ∑ l ∈ fin.toFinset.image natGenerator, Real.log l := by
    rw [Finset.sum_image inj.injOn]
    refine (finsum_mem_eq_finite_toFinset_sum _ fin).trans (Finset.sum_congr rfl fun v _ => ?_)
    rw [w812782, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  rw [e, Nat.cast_prod, Real.log_prod (f := fun l => ((id l : ℕ) : ℝ)) fun l hl => Nat.cast_ne_zero.2 (hT l hl)]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.image_subset_iff.2 fun v w573381 => key v (fin.mem_toFinset.1 w573381)) fun l _ _ => Real.log_natCast_nonneg l

theorem w863605 {s : Fin 4 → ℤ} (hs : ∀ i, s i ≠ 0) (hg : Finset.univ.gcd s = 1) :
    Field.w611714 (fun i => (s i : ℚ)) ≤ Real.log (v925712 s) := by
  refine v708517 (fun l hl => (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter l hl)).ne_zero) ?_
  rintro v ⟨i, j, h1, h2, h3⟩
  have lt : ∀ z : ℤ, v.valuation ℚ z < 1 → (natGenerator v : ℤ) ∣ z := fun z h => by
    rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ)] at h
    have := (v.valuation_lt_one_iff_mem (K := ℚ) (z : 𝓞 ℚ)).1 h
    rwa [w812782, Ideal.mem_span_singleton, ← map_dvd_iff (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)), map_natCast,
      map_intCast, Int.cast_id] at this
  have e : v.valuation ℚ (s j : ℚ) = 1 := le_antisymm (by simpa using (w005303 v (s j) 0).2 (by simp))
    (not_lt.1 fun h => (Nat.prime_iff_prime_int.1 (prime_natGenerator v)).not_dvd_one
      (hg ▸ Finset.dvd_gcd fun k _ => lt _ ((h1 k).trans_lt h)))
  rw [map_div₀, e, div_one] at h2 h3
  exact Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨prime_natGenerator v, Int.natCast_dvd.1
    ((lt _ h2).trans (Finset.dvd_prod_of_mem s (Finset.mem_univ i))),
    Int.natAbs_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun k _ => hs k)⟩, i, lt _ h2,
    fun h => h3.not_ge ((w005303 v (s i) 7).2 h)⟩

theorem w404213 (c x : Fin 4 → ℤ) (k : Fin 4 → ℕ) (hk : ∀ i, 7 ≤ k i) (g : ℤ)
    (s' : Fin 4 → ℤ) (hs : ∀ i, c i * x i ^ k i = g * s' i) (l : ℤ) (hl : Prime l)
    (hlc : ¬ l ∣ ∏ i, c i) (hlg : ¬ l ∣ g) (i : Fin 4) (hli : l ∣ s' i) : l ^ 7 ∣ s' i := by
  have hci : ¬ l ∣ c i := fun h => hlc (h.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  have h1 : l ∣ c i * x i ^ k i := by rw [hs i]; exact Dvd.dvd.mul_left hli g
  have h2 : l ∣ x i := hl.dvd_of_dvd_pow ((hl.dvd_or_dvd h1).resolve_left hci)
  have h3 : l ^ 7 ∣ g * s' i := by
    rw [← hs i]
    exact Dvd.dvd.mul_left ((pow_dvd_pow_of_dvd h2 7).trans (pow_dvd_pow _ (hk i))) _
  have hcop : IsCoprime (l ^ 7) g := ((Prime.coprime_iff_not_dvd hl).2 hlg).pow_left
  exact hcop.dvd_of_dvd_mul_left h3

theorem w746539 (x : Fin 4 → ℤ) (k : Fin 4 → ℕ) (hx : Finset.univ.gcd x = 1) :
    Finset.univ.gcd (fun i => x i ^ k i) = 1 := by
  set d := Finset.univ.gcd (fun i => x i ^ k i) with hd
  have w579870 : 0 ≤ d := Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd)
  by_cases h1 : d.natAbs = 1
  · have := Int.natAbs_of_nonneg w579870
    omega
  obtain ⟨p, hp, hpd⟩ := Int.exists_prime_and_dvd h1
  have hpx : p ∣ Finset.univ.gcd x := Finset.dvd_gcd fun i _ =>
    hp.dvd_of_dvd_pow (hpd.trans (Finset.gcd_dvd (f := fun i => x i ^ k i) (Finset.mem_univ i)))
  rw [hx] at hpx
  exact absurd (isUnit_of_dvd_one hpx) hp.not_isUnit

variable {A B : ℕ} (h : ∀ s : Fin 4 → ℚ, v774258 s → logHeight s ≤ A * Field.w611714 s + B)
include h

theorem w705966 (s : Fin 4 → ℤ) (hp : v774258 s) (hg : Finset.univ.gcd s = 1) (i : Fin 4) :
    (s i).natAbs ≤ 3 ^ B * v925712 s ^ A := by
  have w : (0 : ℝ) < v925712 s := Nat.cast_pos.2 (Finset.prod_pos fun l hl =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter l hl)).pos)
  have a := h (fun i => (s i : ℚ)) ⟨(Int.cast_sum _ _).symm.trans (Int.cast_eq_zero.2 hp.1),
    fun i => Int.cast_ne_zero.2 (hp.2.1 i), fun i j e => (Int.cast_add _ _).symm.trans_ne
      (Int.cast_ne_zero.2 (hp.2.2 i j e))⟩
  have b := Rat.logHeight_eq_max_abs_of_gcd_eq_one hg
  have c : Real.log ((s i).natAbs : ℝ) ≤ Real.log ((⨆ i, |s i| : ℤ) : ℝ) :=
    Real.log_le_log (Nat.cast_pos.2 (Int.natAbs_pos.2 (hp.2.1 i))) (by
      rw [Nat.cast_natAbs]; exact Int.cast_le.2 (le_ciSup (Finite.bddAbove_range fun i => |s i|) i))
  have d : 1 ≤ Real.log 3 := (Real.le_log_iff_exp_le (by norm_num)).2 Real.exp_one_lt_three.le
  have e := mul_le_mul_of_nonneg_left (w863605 hp.2.1 hg) (Nat.cast_nonneg A)
  have f := mul_le_mul_of_nonneg_left d (Nat.cast_nonneg B)
  refine (Nat.cast_le (α := ℝ)).1 ((Real.log_le_log_iff (Nat.cast_pos.2 (Int.natAbs_pos.2 (hp.2.1 i)))
    (by push_cast; positivity)).1 ?_)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  exact (c.trans (b.symm.trans_le a)).trans (by linarith)

theorem v623652 (c x : Fin 4 → ℤ) (k : Fin 4 → ℕ) (hk : ∀ i, 7 ≤ k i) (hP : v774258 fun i => c i * x i ^ k i)
    (hx : Finset.univ.gcd x = 1) (i : Fin 4) : (c i * x i ^ k i).natAbs ≤ 3 ^ B * (∏ i, c i).natAbs ^ (A + 1) := by
  set s : Fin 4 → ℤ := fun i => c i * x i ^ k i with w333378
  obtain ⟨s', hs', hg1⟩ := Finset.extract_gcd s Finset.univ_nonempty
  set g := Finset.univ.gcd s with w697879
  have hs : ∀ i, c i * x i ^ k i = g * s' i := fun i => hs' i (Finset.mem_univ i)
  have hg0 : g ≠ 0 := by
    intro h
    apply hP.2.1 0
    show c 0 * x 0 ^ k 0 = 0
    rw [hs, h, zero_mul]
  have hc0 : ∀ i, c i ≠ 0 := fun i => left_ne_zero_of_mul (hP.2.1 i)
  have w819175 : ∏ i, c i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hc0 i
  have hy := w746539 x k hx
  have w822889 : g ∣ ∏ i, c i := by
    have h1 : ∀ j ∈ (Finset.univ : Finset (Fin 4)), g ∣ (∏ i, c i) * x j ^ k j := by
      intro j _
      have h2 : g ∣ c j * x j ^ k j := Finset.gcd_dvd (f := s) (Finset.mem_univ j)
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      calc g ∣ (∏ i ∈ Finset.univ.erase j, c i) * (c j * x j ^ k j) := Dvd.dvd.mul_left h2 _
        _ = c j * (∏ i ∈ Finset.univ.erase j, c i) * x j ^ k j := by ring
    have h3 := Finset.dvd_gcd h1
    rw [Finset.gcd_mul_left, hy, mul_one, dvd_normalize_iff] at h3
    exact h3
  have w032796 : v774258 s' := by
    refine ⟨?_, ?_, ?_⟩
    · have h := hP.1
      have : ∑ i, (fun i => c i * x i ^ k i) i = g * ∑ i, s' i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hs i
      rw [this] at h
      exact (mul_eq_zero.1 h).resolve_left hg0
    · intro j hj
      apply hP.2.1 j
      show c j * x j ^ k j = 0
      rw [hs, hj, mul_zero]
    · intro a b hab h
      apply hP.2.2 a b hab
      show c a * x a ^ k a + c b * x b ^ k b = 0
      rw [hs, hs, ← mul_add, h, mul_zero]
  have w036682 : ∀ l : ℕ, l ∈ (∏ i, s' i).natAbs.primeFactors.filter
      (fun l : ℕ => ∃ i, (l : ℤ) ∣ s' i ∧ ¬ (l : ℤ) ^ 7 ∣ s' i) → (l : ℤ) ∣ ∏ i, c i := by
    intro l hl
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hl
    obtain ⟨⟨w159769, -, -⟩, j, hj1, hj2⟩ := hl
    by_contra hlc
    exact hj2 (w404213 c x k hk g s' hs l
      (Nat.prime_iff_prime_int.1 w159769) hlc (fun h => hlc (h.trans w822889)) j hj1)
  have w664215 : v925712 s' ∣ (∏ i, c i).natAbs := by
    refine (Finset.prod_dvd_prod_of_subset _ (∏ i, c i).natAbs.primeFactors id ?_).trans
      (Nat.prod_primeFactors_dvd _)
    intro l hl
    have w159769 : l.Prime := (Nat.mem_primeFactors.1 (Finset.mem_filter.1 hl).1).1
    exact Nat.mem_primeFactors.2 ⟨w159769, Int.natCast_dvd.1 (w036682 l hl), Int.natAbs_ne_zero.2 w819175⟩
  have w163632 : 0 < (∏ i, c i).natAbs := Int.natAbs_pos.2 w819175
  have hw : v925712 s' ≤ (∏ i, c i).natAbs := Nat.le_of_dvd w163632 w664215
  have w053551 : g.natAbs ≤ (∏ i, c i).natAbs := Nat.le_of_dvd w163632 (Int.natAbs_dvd_natAbs.2 w822889)
  calc (c i * x i ^ k i).natAbs = g.natAbs * (s' i).natAbs := by rw [← Int.natAbs_mul, hs]
    _ ≤ (∏ i, c i).natAbs * (3 ^ B * v925712 s' ^ A) := Nat.mul_le_mul w053551 (w705966 h s' w032796 hg1 i)
    _ ≤ (∏ i, c i).natAbs * (3 ^ B * (∏ i, c i).natAbs ^ A) := by gcongr
    _ = _ := by ring

end w439130.v817492
