module

public import P.M44073

public section

namespace w387988

open w351061 Height IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma w097549 {v : HeightOneSpectrum (𝓞 F)}
    {W : WeierstrassCurve F} (h : w029572 v W = 0) : v405730 v W = 0 := by
  simp [v405730, h]

private lemma w776304 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) :
    v405730 v W ≤ 2 := by
  unfold v405730
  split_ifs <;> norm_num

private lemma w283854 {S : Finset (HeightOneSpectrum (𝓞 F))}
    {W : WeierstrassCurve F} (hS : ∀ v ∉ S, w029572 v W = 0) :
    w372971 W ≤ (∑ v ∈ S, 2 * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
  unfold w372971
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [finsum_eq_sum_of_support_subset _ (s := S) ?_]
  · refine Finset.sum_le_sum fun v _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast w776304 v W)
      (log_natCast_nonneg _)
  · intro v w573381
    by_contra w651042
    exact w573381 (by simp [w097549 (hS v w651042)])

theorem w526040 : w516546 := by
  intro w513829 F _ _ S
  obtain ⟨A, hA⟩ := w513829 1 one_pos (finrank ℚ F)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  refine (finite_setOfPred_logHeight₁_le F
    (((6 + 1) * ((∑ v ∈ S, 2 * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F) +
      A * (1 + log |(discr F : ℝ)|)) * finrank ℚ F)).subset ?_
  rintro j ⟨W, hΔ, rfl, hS⟩
  change logHeight₁ (w420111 W) ≤ _
  rw [← div_le_iff₀ hd]
  calc logHeight₁ (w420111 W) / finrank ℚ F = ht (w420111 W) := rfl
    _ ≤ (6 + 1) * w372971 W + A * (1 + log |(discr F : ℝ)|) := hA F rfl W hΔ
    _ ≤ _ := by gcongr; exact w283854 hS

end w387988
