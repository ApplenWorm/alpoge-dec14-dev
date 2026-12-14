import Mathlib
import P.M33870
import P.M20871
import P.M58045
import P.M64436
import P.M85065

namespace v648205.w538264

open NumberField NumberField.InfinitePlace Complex IsDedekindDomain

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private def w167803 (c : w043154 K) (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) : ℂ :=
  (∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n then
      c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) / (Real.log n : ℂ)

private theorem w411799 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, hpf⟩ := v481545.w732175 v
  rw [hpf]
  exact hp.two_le.trans (Nat.le_self_pow hf.ne' p)

private theorem w983972 (c : w043154 K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ)
    (hs : 0 < s.re) : ‖c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
  have hq := w411799 v
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
  have h1 : ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal))
      (by linarith)
  calc _ ≤ 1 * ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right (c.norm_le_one _) (by positivity)
    _ < 1 := by rw [one_mul]; exact h1

private theorem w880480 (c : w043154 K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ)
    (hs : 0 < s.re) : 1 - c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have := w983972 c v s hs
  rw [← sub_eq_zero.mp h, norm_one] at this
  exact lt_irrefl _ this

private theorem w907606 (c : w043154 K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) (k : ℕ) :
    LSeries.term (w167803 c v) s (Ideal.absNorm v.asIdeal ^ k) =
      (c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ k / k := by
  have hq := w411799 v
  rw [LSeries.term_def₀ (by simp [w167803])]
  rcases k with _ | m
  · simp [w167803]
  · have hsum : (∑ j ∈ Finset.Icc 1 (Ideal.absNorm v.asIdeal ^ (m + 1)),
        if Ideal.absNorm v.asIdeal ^ j = Ideal.absNorm v.asIdeal ^ (m + 1) then
          c.toFun v.asIdeal ^ j * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) =
        c.toFun v.asIdeal ^ (m + 1) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) := by
      rw [Finset.sum_eq_single (m + 1)]
      · simp
      · intro b _ hb
        rw [ite_eq_right_iff]
        intro h
        exact absurd (Nat.pow_right_injective hq h) hb
      · intro h
        exfalso
        apply h
        rw [Finset.mem_Icc]
        exact ⟨by omega, (Nat.lt_pow_self (by omega)).le⟩
    have w463900 : (Real.log ((Ideal.absNorm v.asIdeal ^ (m + 1) : ℕ) : ℝ) : ℂ) =
        ((m : ℂ) + 1) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) := by
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      ring
    have hlq : (Real.log (Ideal.absNorm v.asIdeal) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact (Real.log_pos (by exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal))).ne'
    have hcp : ((Ideal.absNorm v.asIdeal ^ (m + 1) : ℕ) : ℂ) ^ (-s) =
        ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ (m + 1) := by
      rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
    rw [w167803, hsum, w463900, hcp, mul_pow, Nat.cast_succ]
    have hm : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    field_simp

private theorem w867526 (c : w043154 K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ)
    (hs : 0 < s.re) : LSeriesSummable (w167803 c v) s ∧
      LSeries (w167803 c v) s =
        -Complex.log (1 - c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
  have hq := w411799 v
  have hinj : Function.Injective (fun k : ℕ ↦ Ideal.absNorm v.asIdeal ^ k) :=
    Nat.pow_right_injective hq
  have hsupp : ∀ n ∉ Set.range (fun k : ℕ ↦ Ideal.absNorm v.asIdeal ^ k),
      LSeries.term (w167803 c v) s n = 0 := by
    intro n hn
    rw [LSeries.term_def₀ (by simp [w167803]), w167803, Finset.sum_eq_zero, zero_div, zero_mul]
    intro j _
    rw [ite_eq_right_iff]
    intro h
    exact absurd ⟨j, h⟩ hn
  have hcomp : (LSeries.term (w167803 c v) s) ∘ (fun k : ℕ ↦ Ideal.absNorm v.asIdeal ^ k) =
      fun k : ℕ ↦ (c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ k / k :=
    funext (w907606 c v s)
  have hz := Complex.hasSum_taylorSeries_neg_log (w983972 c v s hs)
  rw [← hcomp] at hz
  refine ⟨(hinj.summable_iff hsupp).mp hz.summable, ?_⟩
  rw [LSeries, ← hinj.tsum_eq (fun n hn ↦ ?_)]
  · exact hz.tsum_eq
  · by_contra h
    exact hn (hsupp n h)

private theorem w303401 (c : w043154 K) (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime)
    (P : Finset (HeightOneSpectrum (𝓞 K)))
    (hP : ∀ v, v ∈ P ↔ ∃ ℓ ∈ T, ℓ ∣ Ideal.absNorm v.asIdeal) (n : ℕ) :
    (if ∀ ℓ ∈ T, ¬ ℓ ∣ n then 0 else c.v471415 n / (Real.log n : ℂ)) =
      ∑ v ∈ P, w167803 c v n := by
  split_ifs with H
  · symm
    refine Finset.sum_eq_zero fun v w573381 ↦ ?_
    obtain ⟨ℓ, w084186, w127989⟩ := (hP v).1 w573381
    rw [w167803, Finset.sum_eq_zero, zero_div]
    intro k hk
    rw [ite_eq_right_iff]
    intro hk'
    have w578897 := (Finset.mem_Icc.1 hk).1
    exact absurd (hk' ▸ dvd_pow w127989 (by omega)) (H ℓ w084186)
  · push Not at H
    obtain ⟨ℓ, w084186, w395648⟩ := H
    rw [w043154.v471415, finsum_eq_sum_of_support_subset _ (s := P) ?_, Finset.sum_div]
    · rfl
    intro v w573381
    rw [Function.mem_support] at w573381
    obtain ⟨k, hk, w532320⟩ := Finset.exists_ne_zero_of_sum_ne_zero w573381
    have w999132 : Ideal.absNorm v.asIdeal ^ k = n := by
      by_contra h
      exact w532320 (by simp [h])
    rw [Finset.mem_coe, hP]
    obtain ⟨p, f, hp, hf, hpf⟩ := v481545.w732175 v
    have h1 : ℓ ∣ (p ^ f) ^ k := by rw [← hpf, w999132]; exact w395648
    have w159769 : ℓ = p :=
      (Nat.prime_dvd_prime_iff_eq (hT ℓ w084186) hp).1
        ((hT ℓ w084186).dvd_of_dvd_pow ((hT ℓ w084186).dvd_of_dvd_pow h1))
    refine ⟨ℓ, w084186, ?_⟩
    rw [hpf, w159769]
    exact dvd_pow_self p hf.ne'

private theorem w222989 (c : w043154 K) (s : ℂ) (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ c.v471415 n / (Real.log n : ℂ)) s := by
  have hΛ : Summable fun n ↦ ‖LSeries.term c.v471415 s n‖ :=
    summable_norm_iff.mpr (c.w315403 hs)
  show Summable (LSeries.term _ s)
  refine Summable.of_norm_bounded (hΛ.div_const (Real.log 2)) fun n ↦ ?_
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp [LSeries.term]
    all_goals positivity
  · have w143865 : n ≠ 0 := by omega
    rw [LSeries.term_of_ne_zero w143865, LSeries.term_of_ne_zero w143865]
    have w083048 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have w667311 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    rw [show c.v471415 n        / (Real.log n : ℂ) / (n : ℂ) ^ s =
      (c.v471415 n / (n         : ℂ) ^ s) * ((Real.log n : ℝ) : ℂ)⁻¹ by ring]
    rw [norm_mul, norm_inv,     Complex.norm_real, Real.norm_of_nonneg w083048.le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.log_pos (by norm_num)) w667311) (norm_nonneg _)

theorem w454555 (c : w043154 K) (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime) :
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧ (∀ s : ℂ, 0 < s.re → A s ≠ 0) ∧
      ∀ s : ℂ, 1 < s.re → A s * c.w040367 s =
        exp (LSeries (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.v471415 n / (Real.log n : ℂ) else 0)
          s) := by
  classical
  have hfin : {v : HeightOneSpectrum (𝓞 K) | ∃ ℓ ∈ T, ℓ ∣ Ideal.absNorm v.asIdeal}.Finite := by
    refine Set.Finite.subset (T.finite_toSet.biUnion
      (t := fun ℓ ↦ {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ Ideal.span {(ℓ : 𝓞 K)}})
      fun ℓ hℓ ↦ Ideal.finite_factors (by simp [(hT ℓ hℓ).ne_zero])) ?_
    rintro v ⟨ℓ, w084186, w127989⟩
    simp only [Set.mem_iUnion]
    refine ⟨ℓ, w084186, ?_⟩
    show v.asIdeal ∣ Ideal.span {(ℓ : 𝓞 K)}
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    obtain ⟨p, f, hp, hf, hpf⟩ := v481545.w732175 v
    have w159769 : ℓ = p := (Nat.prime_dvd_prime_iff_eq (hT ℓ w084186) hp).1
      ((hT ℓ w084186).dvd_of_dvd_pow (hpf ▸ w127989))
    have hmem := Ideal.absNorm_mem v.asIdeal
    rw [hpf, Nat.cast_pow] at hmem
    rw [w159769]
    exact v.isPrime.mem_of_pow_mem f hmem
  set P := hfin.toFinset with w799076
  have hP : ∀ v, v ∈ P ↔ ∃ ℓ ∈ T, ℓ ∣ Ideal.absNorm v.asIdeal := fun v ↦ by
    rw [w799076, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨fun s ↦ ∏ v ∈ P, (1 - c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)),
    ?_, ?_, ?_⟩
  · refine Differentiable.fun_finsetProd fun v _ ↦ ?_
    have w190203 : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := by
      have := w411799 v
      exact_mod_cast (by omega : Ideal.absNorm v.asIdeal ≠ 0)
    exact (differentiable_const _).sub
      ((differentiable_const _).mul (differentiable_id.neg.const_cpow (Or.inl w190203)))
  · intro s hs
    exact Finset.prod_ne_zero_iff.mpr fun v _ ↦ w880480 c v s hs
  · intro s hs
    have hs0 : 0 < s.re := by linarith
    rw [c.w619656 hs]
    have w296595 := w222989 c s hs
    have w143919 : ∀ v ∈ P, LSeriesSummable (w167803 c v) s :=
      fun v _ ↦ (w867526 c v s hs0).1
    have hrS : LSeriesSummable (∑ v ∈ P, w167803 c v) s := LSeriesSummable.sum w143919
    have hfg : (fun n ↦ c.v471415 n / (Real.log n : ℂ)) =
        (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.v471415 n / (Real.log n : ℂ) else 0) +
          ∑ v ∈ P, w167803 c v := by
      funext n
      rw [Pi.add_apply, Finset.sum_apply, ← w303401 c T hT P hP n]
      split_ifs <;> simp
    have w044020 : LSeriesSummable
        (fun n ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.v471415 n / (Real.log n : ℂ) else 0) s := by
      have := w296595.sub hrS
      rw [hfg, add_sub_cancel_right] at this
      exact this
    rw [hfg, LSeries_add w044020 hrS, LSeries_sum w143919, Complex.exp_add, Complex.exp_sum]
    have hloc : ∀ v ∈ P, exp (LSeries (w167803 c v) s) =
        (1 - c.toFun v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ := by
      intro v _
      rw [(w867526 c v s hs0).2, Complex.exp_neg, Complex.exp_log
        (w880480 c v s hs0)]
    rw [Finset.prod_congr rfl hloc, mul_left_comm, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun v _ ↦ mul_inv_cancel₀ (w880480 c v s hs0), mul_one]

end

end v648205.w538264
