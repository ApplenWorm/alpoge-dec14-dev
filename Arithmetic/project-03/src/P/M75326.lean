module
public import P.M12422

public section

noncomputable section

namespace w439130.w611278

open NumberField IsDedekindDomain Module UniqueFactorizationMonoid

section w621245

variable {K : Type} [Field K] [NumberField K]

private lemma w871194 {a : 𝓞 K} (ha : a ≠ 0) {w : Ideal (𝓞 K)}
    (hw : w.IsPrime) (hw0 : w ≠ ⊥) (haw : a ∈ w) :
    w ∈ (normalizedFactors (Ideal.span {a})).toFinset := by
  have w477261 : Ideal.span {a} ≠ 0 := by
    rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  have hdvd : w ∣ Ideal.span {a} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr haw)
  obtain ⟨q, hq, hwq⟩ := exists_mem_normalizedFactors_of_dvd w477261
    (Ideal.prime_of_isPrime hw0 hw).irreducible hdvd
  rw [associated_iff_eq] at hwq
  rw [Multiset.mem_toFinset, hwq]
  exact hq

private lemma w724134 (n : ℕ) (hn : 0 < n) :
    ∑ w ∈ (normalizedFactors (Ideal.span {(n : 𝓞 K)})).toFinset,
        Real.log (Ideal.absNorm w) ≤ finrank ℚ K * Real.log n := by
  set T := (normalizedFactors (Ideal.span {(n : 𝓞 K)})).toFinset
  have w477261 : Ideal.span {(n : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hn.ne'
  have hnorm : Ideal.absNorm (Ideal.span {(n : 𝓞 K)}) = n ^ finrank ℚ K := by
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 K)),
      Algebra.norm_algebraMap, RingOfIntegers.rank]
    simp
  have w728137 : ∏ w ∈ T, w ∣ Ideal.span {(n : 𝓞 K)} := by
    have h1 : ∏ w ∈ T, w ∣ (normalizedFactors (Ideal.span {(n : 𝓞 K)})).prod :=
      Multiset.toFinset_prod_dvd_prod _
    rwa [(associated_iff_eq.mp (prod_normalizedFactors w477261))] at h1
  have hdvd : Ideal.absNorm (∏ w ∈ T, w) ∣ n ^ finrank ℚ K := hnorm ▸ map_dvd _ w728137
  have hpos : 0 < Ideal.absNorm (∏ w ∈ T, w) :=
    Nat.pos_of_dvd_of_pos hdvd (pow_pos hn _)
  have w713276 : ∀ w ∈ T, (Ideal.absNorm w : ℝ) ≠ 0 := by
    intro w hw
    have h0 : ∏ w ∈ T, Ideal.absNorm w ≠ 0 := by rw [← map_prod]; exact hpos.ne'
    exact_mod_cast Finset.prod_ne_zero_iff.mp h0 w hw
  rw [← Real.log_prod w713276, ← Real.log_pow, ← Nat.cast_prod, ← map_prod]
  apply Real.log_le_log (by exact_mod_cast hpos)
  exact_mod_cast Nat.le_of_dvd (pow_pos hn _) hdvd

end w621245

theorem w431603 : w385240 := by
  intro hT D d
  obtain ⟨C₀, hC₀⟩ := hT D d
  refine ⟨D * d * (|C₀| + Real.log D.factorial), ?_⟩
  intro K L _ _ _ _ _ _ hd hD S hS
  set T := (normalizedFactors (Ideal.span {((D.factorial : ℕ) : 𝓞 K)})).toFinset
  set S' := S.image (·.asIdeal) ∪ T
  have hunr : ∀ w : Ideal (𝓞 K), w.IsPrime → w ≠ ⊥ → w ∉ S' →
      Algebra.IsUnramifiedIn (𝓞 L) w := by
    intro w hw hw0 w945463
    exact hS ⟨w, hw, hw0⟩ (fun h => w945463 (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ h)))
      (fun h => w945463 (Finset.mem_union_right _ (w871194
        (by exact_mod_cast (Nat.factorial_pos D).ne') hw hw0 h)))
  have h := hC₀ K L hd hD S' hunr
  have w372449 : (0 : ℝ) < d := by
    rw [← hd]; exact_mod_cast finrank_pos
  have hnpos : (0 : ℝ) < finrank K L := by exact_mod_cast finrank_pos
  have w125541 : (finrank ℚ L : ℝ) = d * finrank K L := by
    rw [← Module.finrank_mul_finrank ℚ K L, hd]; push_cast; ring
  rw [w125541, hd, div_le_iff₀ (mul_pos w372449 hnpos)] at h
  have w463900 : ∀ w : Ideal (𝓞 K), 0 ≤ Real.log (Ideal.absNorm w) := fun w =>
    Real.log_natCast_nonneg _
  have himage : ∑ w ∈ S.image (·.asIdeal), Real.log (Ideal.absNorm w) =
      ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) :=
    Finset.sum_image fun x _ y _ hxy => HeightOneSpectrum.ext hxy
  have hunion : ∑ w ∈ S', Real.log (Ideal.absNorm w) ≤
      ∑ w ∈ S.image (·.asIdeal), Real.log (Ideal.absNorm w) +
        ∑ w ∈ T, Real.log (Ideal.absNorm w) := by
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun w _ => w463900 w)
  have w555678 := w724134 (K := K) D.factorial (Nat.factorial_pos D)
  rw [hd] at w555678
  set n : ℝ := (finrank K L : ℝ)
  set A := Real.log |(discr K : ℝ)|
  set σ := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal)
  set σ' := ∑ w ∈ S', Real.log (Ideal.absNorm w)
  set ℓ := Real.log (D.factorial : ℝ)
  have hσ' : σ' ≤ σ + d * ℓ := by linarith
  have hℓ : 0 ≤ ℓ := Real.log_natCast_nonneg _
  have w446003 : n ≤ D := Nat.cast_le.mpr hD
  have h1 : (A / d + 1 / d * σ' + C₀) * (d * n) = n * A + n * σ' + d * n * C₀ := by
    field_simp
  have h2 : n * σ' ≤ n * (σ + d * ℓ) := mul_le_mul_of_nonneg_left hσ' hnpos.le
  have h3 : n * d * (C₀ + ℓ) ≤ n * d * (|C₀| + ℓ) :=
    mul_le_mul_of_nonneg_left (by linarith [le_abs_self C₀]) (by positivity)
  have h4 : n * d * (|C₀| + ℓ) ≤ D * d * (|C₀| + ℓ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w446003 w372449.le) (by positivity)
  rw [h1] at h
  linarith

end w439130.w611278
