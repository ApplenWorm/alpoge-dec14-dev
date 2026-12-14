import Mathlib
import P.M08264
import P.M80679

namespace v648205

namespace w052580

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {K : Type*} [Field K] [NumberField K]

private lemma w949261 (N : ℕ) (hN : N ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | (N : 𝓞 K) ∈ v.asIdeal}.Finite := by
  have h0 : Ideal.span {(N : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hN
  refine (Ideal.finite_factors h0).subset ?_
  intro v w573381
  exact Ideal.dvd_span_singleton.mpr w573381

private lemma v142292 (v : HeightOneSpectrum (𝓞 K)) :
    1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  omega

private lemma w045933 (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 0 < s.re) :
    ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ < 1 := by
  have h1 := v142292 v
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  apply Real.rpow_lt_one_of_one_lt_of_neg
  · exact_mod_cast h1
  · rw [Complex.neg_re]; linarith

private lemma w423913 (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 0 < s.re) :
    1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h' : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
  have := w045933 v hs
  rw [h', norm_one] at this
  exact lt_irrefl _ this

private lemma w664869 (N : ℕ) (hN : N ≠ 0) (s : ℂ) :
    w776069 N K s = ∏ v ∈ (w949261 (K := K) N hN).toFinset,
      (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
  unfold w776069
  rw [finprod_eq_prod_of_mulSupport_subset (s := (w949261 (K := K) N hN).toFinset)]
  · apply Finset.prod_congr rfl
    intro v w573381
    have hv' : (N : 𝓞 K) ∈ v.asIdeal := by simpa using w573381
    simp only [hv', ↓reduceIte]
  · intro v w573381
    simp only [Function.mem_mulSupport] at w573381
    have w573381 : (N : 𝓞 K) ∈ v.asIdeal := by
      by_contra h'
      simp [h'] at w573381
    rw [Set.Finite.coe_toFinset]
    exact w573381

open scoped Classical in
private lemma w098194 (N : ℕ) (hN : N ≠ 0) (s : ℂ) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 K), if (N : 𝓞 K) ∈ v.asIdeal then
        -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) else 0) =
      ∑ v ∈ (w949261 (K := K) N hN).toFinset,
        -Complex.log (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
  rw [finsum_eq_sum_of_support_subset (s := (w949261 (K := K) N hN).toFinset)]
  · apply Finset.sum_congr rfl
    intro v w573381
    have hv' : (N : 𝓞 K) ∈ v.asIdeal := by simpa using w573381
    simp only [hv', ↓reduceIte]
  · intro v w573381
    simp only [Function.mem_support] at w573381
    have w573381 : (N : 𝓞 K) ∈ v.asIdeal := by
      by_contra h'
      simp [h'] at w573381
    rw [Set.Finite.coe_toFinset]
    exact w573381

theorem w736161 {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    w776069 N K s =
      exp (-LSeries (fun n ↦ (w005992 N K n : ℂ) / (Real.log n : ℂ)) s) := by
  classical
  rw [w748774 hN hs, w098194 N hN s, w664869 N hN s,
    Finset.sum_neg_distrib, neg_neg, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro v _
  rw [Complex.exp_log (w423913 v hs)]

theorem w572350 {N : ℕ} (hN : N ≠ 0) : Differentiable ℂ (w776069 N K) := by
  have h : w776069 N K = ∏ v ∈ (w949261 (K := K) N hN).toFinset,
      (fun s : ℂ ↦ 1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
    funext s
    rw [Finset.prod_apply, w664869 N hN s]
  rw [h]
  apply Differentiable.finsetProd
  intro v _
  have w713276 : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ≠ 0 := by
    have := v142292 v
    exact_mod_cast (by omega : Ideal.absNorm v.asIdeal ≠ 0)
  exact (differentiable_const 1).sub (differentiable_id.neg.const_cpow (Or.inl w713276))

theorem w230730 {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) : w776069 N K s ≠ 0 := by
  rw [w736161 hN hs]
  exact Complex.exp_ne_zero _

end w052580

end v648205
