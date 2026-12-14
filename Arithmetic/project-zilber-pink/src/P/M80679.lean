import Mathlib
import P.M08264
import P.M55028

namespace v648205

namespace w052580

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {K : Type*} [Field K] [NumberField K]

private lemma w949261 (N : ℕ) (hN : N ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | (N : 𝓞 K) ∈ v.asIdeal}.Finite := by
  have h0 : (N : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hI : Ideal.span {(N : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact h0
  exact (Ideal.finite_factors hI).subset fun v w573381 => Ideal.dvd_span_singleton.mpr w573381

private lemma w411799 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

private lemma v525716 (N : ℕ) (hN : N ≠ 0) (n : ℕ) :
    (w005992 N K n : ℂ) / (Real.log n : ℂ) =
      ∑ v ∈ (w949261 (K := K) N hN).toFinset, ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then (1 / k : ℂ) else 0 := by
  classical
  have hB := w949261 (K := K) N hN
  unfold w005992
  rw [finsum_eq_sum_of_support_subset (s := hB.toFinset)]
  · rw [Complex.ofReal_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun v w573381 => ?_
    have w974297 : (N : 𝓞 K) ∈ v.asIdeal := hB.mem_toFinset.mp w573381
    rw [Complex.ofReal_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have w578897 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    by_cases h : Ideal.absNorm v.asIdeal ^ k = n
    · rw [ite_eq_left ⟨w974297, h⟩, ite_eq_left h]
      subst h
      have h2 := w411799 v
      have hlt : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
        exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)
      have w463900 : Real.log (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := (Real.log_pos hlt).ne'
      have w980973 : ((Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr w463900
      have w532320 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      rw [Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
      field_simp
    · rw [ite_eq_right (fun h' => h h'.2), ite_eq_right h]
      simp
  · intro v w573381
    rw [Set.Finite.coe_toFinset]
    by_contra w847921
    exact w573381 (Finset.sum_eq_zero fun k _ => ite_eq_right fun h' => w847921 h'.1)

private lemma w951909 (N : ℕ) (hN : N ≠ 0) :
    (fun n : ℕ ↦ (w005992 N K n : ℂ) / (Real.log n : ℂ)) =
      ∑ v ∈ (w949261 (K := K) N hN).toFinset, fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then (1 / k : ℂ) else 0 := by
  funext n
  rw [Finset.sum_apply]
  exact v525716 N hN n

theorem w198578 {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    LSeriesSummable (fun n ↦ (w005992 N K n : ℂ) / (Real.log n : ℂ)) s := by
  rw [w951909 N hN]
  exact LSeriesSummable.sum fun v _ => (w620826 (w411799 v) hs).summable

open scoped Classical in
theorem w748774 {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    LSeries (fun n ↦ (w005992 N K n : ℂ) / (Real.log n : ℂ)) s =
      ∑ᶠ v : HeightOneSpectrum (𝓞 K), if (N : 𝓞 K) ∈ v.asIdeal then
        -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) else 0 := by
  have hB := w949261 (K := K) N hN
  rw [w951909 N hN,
    LSeries_sum fun v _ => (w620826 (w411799 v) hs).summable,
    finsum_eq_sum_of_support_subset (s := hB.toFinset)]
  · refine Finset.sum_congr rfl fun v w573381 => ?_
    have w974297 : (N : 𝓞 K) ∈ v.asIdeal := hB.mem_toFinset.mp w573381
    rw [ite_eq_left w974297]
    exact (w620826 (w411799 v) hs).tsum_eq
  · intro v w573381
    rw [Set.Finite.coe_toFinset]
    by_contra w847921
    exact w573381 (ite_eq_right w847921)

end w052580

end v648205
