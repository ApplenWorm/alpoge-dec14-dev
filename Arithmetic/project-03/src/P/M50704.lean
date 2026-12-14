module
public import P.M38663

public section

noncomputable section

namespace w439130.w611278

open NumberField IsDedekindDomain Module

variable {K : Type} [Field K] [NumberField K]

private lemma w940062 {y : 𝓞 K} (hy : y ≠ 0) :
    {w : HeightOneSpectrum (𝓞 K) | y ∈ w.asIdeal}.Finite := by
  have h : (Ideal.span {y} : Ideal (𝓞 K)) ≠ 0 := mt Ideal.span_singleton_eq_bot.1 hy
  exact (Ideal.finite_factors h).subset fun w hw => Ideal.dvd_span_singleton.2 hw

private lemma v184600 (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 K)}) = n ^ finrank ℚ K := by
  rw [Ideal.absNorm_span_singleton]
  have e : ((n : 𝓞 K)) = algebraMap ℤ (𝓞 K) (n : ℤ) := by simp
  rw [e, Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]

private lemma w245201 {y : 𝓞 K} (hy : y ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT : ∀ w ∈ T, y ∈ w.asIdeal) :
    ∑ w ∈ T, Real.log (Ideal.absNorm w.asIdeal) ≤
      Real.log (Ideal.absNorm (Ideal.span {y}) : ℝ) := by
  have h0 : ∀ {J : Ideal (𝓞 K)}, J ≠ ⊥ → Ideal.absNorm J ≠ 0 := fun w513829 =>
    mt Ideal.absNorm_eq_zero_iff.1 w513829
  have hI : (Ideal.span {y} : Ideal (𝓞 K)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.1 hy
  have h1 : ∏ w ∈ T, w.asIdeal ∣ Ideal.span {y} :=
    Finset.prod_dvd_of_coprime (fun v _ w _ ne => v.isCoprime_of_ne w ne)
      fun w hw => Ideal.dvd_span_singleton.2 (hT w hw)
  have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero (h0 hI)) (map_dvd Ideal.absNorm h1)
  rw [map_prod] at h2
  have h3 : ∀ w ∈ T, (0 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := fun w _ =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (h0 w.ne_bot))
  rw [← Real.log_prod fun w hw => (h3 w hw).ne']
  exact Real.log_le_log (Finset.prod_pos h3) (by exact_mod_cast h2)

theorem w605441 : w932106 := by
  intro K _ _ n hn
  have hy : (n : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hf := w940062 hy
  refine ⟨hf.toFinset, fun w hw => hf.mem_toFinset.2 hw, ?_⟩
  refine (w245201 hy _ fun w hw => hf.mem_toFinset.1 hw).trans_eq ?_
  rw [v184600, Nat.cast_pow, Real.log_pow]

end w439130.w611278
