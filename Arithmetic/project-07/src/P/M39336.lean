module
public import P.M40439
public import P.M99787

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma w269874 {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal ∧
      Real.log p ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  have hN : Ideal.absNorm v.asIdeal ≠ 0 :=
    (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  have hmem : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 K) ∈ v.asIdeal := Ideal.absNorm_mem _
  rw [← Nat.prod_primeFactorsList hN, Nat.cast_list_prod, ← Multiset.prod_coe,
    v.isPrime.multiset_prod_mem_iff_exists_mem] at hmem
  obtain ⟨a, ha, hav⟩ := hmem
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp ha)
  refine ⟨q, Nat.prime_of_mem_primeFactorsList hq, hav, ?_⟩
  exact Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primeFactorsList hq).pos)
    (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.dvd_of_mem_primeFactorsList hq))

theorem w976154 {K : Type} [Field K] [NumberField K] (x : K) (hx : x ≠ 0) :
    ∃ S : Finset ℕ, (∀ l ∈ S, l.Prime) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), w698702 v x ≠ 0 → ∃ l ∈ S, (l : 𝓞 K) ∈ v.asIdeal) ∧
      ∑ l ∈ S, Real.log l ≤ 2 * finrank ℚ K * ht x := by
  classical
  choose p hp w710571 w463900 using w269874 (K := K)
  refine ⟨(w241348 x).image p, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hl
    exact hp v
  · intro v w573381
    refine ⟨p v, Finset.mem_image_of_mem _ ((w172054 hx).mpr fun h1 ↦ w573381 ?_), w710571 v⟩
    simp [w698702, h1]
  · have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
    calc ∑ l ∈ (w241348 x).image p, Real.log l
        ≤ ∑ v ∈ w241348 x, Real.log (p v) :=
          Finset.sum_image_le_of_nonneg fun _ _ ↦ Real.log_natCast_nonneg _
      _ ≤ ∑ v ∈ w241348 x, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
          Finset.sum_le_sum fun v _ ↦ w463900 v
      _ = finrank ℚ K * w698540 (w241348 x) := by
          rw [w698540, mul_div_cancel₀ _ hd.ne']
      _ ≤ finrank ℚ K * (2 * ht x) :=
          mul_le_mul_of_nonneg_left (w790976 x) hd.le
      _ = 2 * finrank ℚ K * ht x := by ring

end w387988
