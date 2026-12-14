module
public import P.M11876

@[expose] public section

noncomputable section

namespace w439130.w250134

open NumberField IsDedekindDomain Module

variable {F : Type} [Field F] [NumberField F]

theorem w245201 {N : ℕ} (hN : 0 < N) (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : ∀ l ∈ T, (N : 𝓞 F) ∈ l.asIdeal) :
    ∑ l ∈ T, Real.log (Ideal.absNorm l.asIdeal) ≤ finrank ℚ F * Real.log N := by
  have hdvd : (∏ l ∈ T, l.asIdeal) ∣ Ideal.span {(N : 𝓞 F)} := by
    refine Finset.prod_dvd_of_coprime (fun l _ m _ hlm => ?_) fun l hl => ?_
    · exact Ideal.isCoprime_of_isMaximal fun h => hlm (HeightOneSpectrum.ext h)
    · exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (hT l hl))
  have hle : ∏ l ∈ T, Ideal.absNorm l.asIdeal ≤ N ^ finrank ℚ F := by
    rw [← map_prod, ← NumberField.RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]
    exact Nat.le_of_dvd (by rw [Ideal.absNorm_span_natCast]; positivity) (map_dvd _ hdvd)
  have w713276 : ∀ l ∈ T, (Ideal.absNorm l.asIdeal : ℝ) ≠ 0 := fun l _ => by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr l.ne_bot)
  rw [← Real.log_prod w713276, ← Real.log_pow]
  apply Real.log_le_log (Finset.prod_pos fun l hl => lt_of_le_of_ne (by positivity) (w713276 l hl).symm)
  exact_mod_cast hle

private lemma w130868 (S : Finset (HeightOneSpectrum (𝓞 F))) :
    0 ≤ (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal)) / finrank ℚ F :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

private lemma w564298 : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem w964611 (S : Finset (HeightOneSpectrum (𝓞 F))) : 1 ≤ w969218 F S := by
  have := w130868 S
  have := w564298 (F := F)
  unfold w969218
  linarith

theorem w839491 (S : Finset (HeightOneSpectrum (𝓞 F))) :
    1 + Real.log |(discr F : ℝ)| ≤ w969218 F S := by
  have := w130868 S
  unfold w969218
  linarith

theorem w239371 (c : ℕ) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ S' : Finset (HeightOneSpectrum (𝓞 F)), S ⊆ S' ∧
      (∀ l ∉ S', ∀ i : ℕ, 0 < i → i ≤ c → (i : 𝓞 F) ∉ l.asIdeal) ∧
      w969218 F S' ≤ (1 + Real.log c.factorial) * w969218 F S := by
  classical
  have w713276 : Ideal.span {((c.factorial : ℕ) : 𝓞 F)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast c.factorial_ne_zero
  set T := (Ideal.finite_factors w713276).toFinset
  have hT : ∀ l ∈ T, ((c.factorial : ℕ) : 𝓞 F) ∈ l.asIdeal := fun l hl => by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Ideal.dvd_iff_le,
      Ideal.span_singleton_le_iff_mem] at hl
    exact hl
  refine ⟨S ∪ T, Finset.subset_union_left, fun l hl i hi hic w425870 => hl ?_, ?_⟩
  · refine Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr ?_)
    rw [Set.mem_ofPred_eq, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hi hic
    rw [hk, Nat.cast_mul]
    exact l.asIdeal.mul_mem_right _ w425870
  have hsum := w245201 (F := F) c.factorial_pos T hT
  have w916552 := Finset.sum_union_inter (s₁ := S) (s₂ := T)
    (f := fun l => Real.log (Ideal.absNorm l.asIdeal))
  have hint : 0 ≤ ∑ l ∈ S ∩ T, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hST : (∑ l ∈ S ∪ T, Real.log (Ideal.absNorm l.asIdeal)) / finrank ℚ F ≤
      (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal)) / finrank ℚ F + Real.log c.factorial := by
    rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
    linarith
  have h1 := w964611 S
  have hc : 0 ≤ Real.log c.factorial := Real.log_natCast_nonneg _
  unfold w969218 at h1 ⊢
  nlinarith

end w439130.w250134
