module

public import P.M24121
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

namespace w387988

open w351061 NumberField IsDedekindDomain Polynomial Module Rat.HeightOneSpectrum

private theorem w051387 (A B : ℤ) :
    (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) =
      (X ^ 3 + C A * X + C B : ℤ[X]).map (Int.castRingHom ℚ) := by
  simp [Polynomial.map_add, Polynomial.map_mul]

private theorem w857942 (A B : ℤ) (i : ℕ) :
    IsIntegral ℤ ((X ^ 3 + C (A : ℚ) * X + C (B : ℚ)).coeff i) := by
  have hint : ∀ n : ℤ, IsIntegral ℤ (n : ℚ) := fun n => by
    simpa using isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := n)
  rw [w051387, coeff_map, eq_intCast]
  exact hint _

private theorem w677093 (A B : ℤ) : (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)).Monic := by
  monicity!

private theorem w793079 (A B : ℤ) :
    (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)).natDegree = 3 := by
  compute_degree!

private theorem w646978 {A B : ℤ} (h : w160820 A B ≠ 0) :
    Squarefree (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) := by
  refine Polynomial.Separable.squarefree ?_
  have hD : ((w160820 A B : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h
  have w197245 : derivative (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) = 3 * X ^ 2 + C (A : ℚ) := by
    rw [derivative_add, derivative_add, derivative_X_pow, derivative_C_mul_X, derivative_C,
      add_zero]
    norm_num [C_ofNat]
  have hC : C ((w160820 A B : ℤ) : ℚ) = 4 * C (A : ℚ) ^ 3 + 27 * C (B : ℚ) ^ 2 := by
    simp only [w160820, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, C_add, C_mul,
      C_pow, C_ofNat]
  have key : (27 * C (B : ℚ) - 18 * C (A : ℚ) * X) * (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) +
      (6 * C (A : ℚ) * X ^ 2 - 9 * C (B : ℚ) * X + 4 * C (A : ℚ) ^ 2) *
        derivative (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) = C ((w160820 A B : ℤ) : ℚ) := by
    rw [w197245, hC]
    ring
  unfold Polynomial.Separable
  refine ⟨C ((w160820 A B : ℤ) : ℚ)⁻¹ * (27 * C (B : ℚ) - 18 * C (A : ℚ) * X),
    C ((w160820 A B : ℤ) : ℚ)⁻¹ * (6 * C (A : ℚ) * X ^ 2 - 9 * C (B : ℚ) * X + 4 * C (A : ℚ) ^ 2),
    ?_⟩
  have hinv : C ((w160820 A B : ℤ) : ℚ)⁻¹ * C ((w160820 A B : ℤ) : ℚ) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hD, C_1]
  linear_combination C ((w160820 A B : ℤ) : ℚ)⁻¹ * key + hinv

private theorem w816525 (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) :
    (n : 𝓞 ℚ) ∈ v.asIdeal ↔ natGenerator v ∣ n := by
  rw [natGenerator_dvd_iff, ← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) n,
    Ideal.apply_mem_of_equiv_iff]

private theorem w560559 (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚ) :
    v.valuation ℚ x ≤ 1 ↔ ¬ natGenerator v ∣ x.den := by
  rw [Rat.valuation_le_one_iff_den, w816525]

private theorem w301619 (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal = Ideal.span {((natGenerator v : ℕ) : 𝓞 ℚ)} := by
  have h := congrArg (Ideal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm) (span_natGenerator v)
  rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.map_symm,
    Ideal.comap_map_of_bijective _ (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).bijective] at h
  exact h.symm

private theorem w863634 (v : HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.absNorm v.asIdeal = natGenerator v := by
  rw [w301619, Ideal.absNorm_span_natCast, RingOfIntegers.rank, finrank_self, pow_one]

private theorem w293424 :
    Function.Injective (natGenerator : HeightOneSpectrum (𝓞 ℚ) → ℕ) := fun _ _ h =>
  primesEquiv.injective (Subtype.ext h)

private theorem w385536 (n : ℤ) {M : ℝ} (h1 : |(n : ℝ)| ≤ M) (h2 : 1 ≤ M) :
    ht (n : ℚ) ≤ Real.log M := by
  simp only [ht, finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max, Rat.num_intCast,
    Rat.den_intCast]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  exact max_le (by simpa using h1) h2

public theorem w079218 : w728832 := by
  intro c hc A B hD S x y hxy hden
  set S' : Finset (HeightOneSpectrum (𝓞 ℚ)) := S.preimage natGenerator
    w293424.injOn with hS'
  have hx : w894528 S' x := fun v w573381 => by
    rw [w560559]
    intro hdvd
    apply w573381
    rw [hS', Finset.mem_preimage]
    exact hden _ (Nat.mem_primeFactors.2 ⟨prime_natGenerator v, hdvd, x.den_nz⟩)
  have hy : w894528 S' y := fun v w573381 => by
    have hxv := hx v w573381
    have hint : ∀ n : ℤ, v.valuation ℚ (n : ℚ) ≤ 1 := fun n => by
      rw [w560559]
      simp [(prime_natGenerator v).ne_one]
    have h2 : v.valuation ℚ y ^ 2 ≤ 1 := by
      rw [← map_pow, hxy]
      refine (Valuation.map_add _ _ _).trans
        (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_)) (hint B))
      · rw [map_pow]
        exact pow_le_one' hxv 3
      · rw [map_mul]
        exact mul_le_one' (hint A) hxv
    by_contra hlt
    exact absurd h2 (not_le.2 (one_lt_pow' (not_le.1 hlt) two_ne_zero))
  have key := hc ℚ (finrank_self ℚ) _ (w677093 A B) (w793079 A B)
    (w646978 hD) (w857942 A B) S' 2 x y rfl hx hy
    (by simp [hxy])
  simp only [discr_rat, Int.cast_one, abs_one, Real.log_one, add_zero] at key
  have w774704 : ht x = Height.logHeight₁ x := by simp [ht]
  have hJ1 : (1 : ℝ) ≤ max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2 :=
    le_trans (by norm_num) (le_max_right _ _)
  have w513829 : 0 ≤ w444119 A B := Real.log_nonneg hJ1
  have hA : ht (A : ℚ) ≤ w444119 A B := by
    refine w385536 A ?_ hJ1
    rcases le_or_gt |(A : ℝ)| 1 with h | h
    · exact le_trans (by linarith) (le_max_right _ _)
    · refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_left _ _))
      exact le_self_pow₀ h.le (by norm_num)
  have hB : ht (B : ℚ) ≤ w444119 A B := by
    refine w385536 B ?_ hJ1
    rcases le_or_gt |(B : ℝ)| 1 with h | h
    · exact le_trans (by linarith) (le_max_right _ _)
    · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
      rw [← sq_abs]
      exact le_self_pow₀ h.le two_ne_zero
  have h0 : ht (0 : ℚ) = 0 := by simp [ht, Height.logHeight₁_zero]
  have h1 : ht (1 : ℚ) = 0 := by simp [ht, Height.logHeight₁_one]
  have w639332 : w155489 (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) ≤ 2 * w444119 A B := by
    simp only [w155489, w793079, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    norm_num [h0, h1]
    linarith
  have hsum : 0 ≤ ∑ p ∈ S, Real.log p := Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
  have hnorm : w698540 S' ≤ ∑ p ∈ S, Real.log p := by
    classical
    simp only [w698540, finrank_self, Nat.cast_one, div_one, w863634]
    rw [hS', Finset.sum_preimage' natGenerator S _ (fun p : ℕ => Real.log p)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun p _ _ => Real.log_natCast_nonneg p
  rw [w774704] at key
  have hT : 1 + w155489 (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) + w698540 S' ≤
      2 * (1 + w444119 A B + ∑ p ∈ S, Real.log p) := by
    linarith
  have e2 := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (α := ℝ) c)
  linarith

end w387988

