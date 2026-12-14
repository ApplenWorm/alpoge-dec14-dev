module

public import P.M22359

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module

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

theorem w102997 : w909369 := by
  intro A hH d F _ _ hd S W hΔ hS
  have w513829 := hH d 0 F hd W hΔ
  have w955369 : (6 + 1 / (((0 : ℕ) : ℝ) + 1)) = 7 := by norm_num
  rw [w955369] at w513829
  have hT := w283854 hS
  rw [hd, ← Finset.mul_sum] at hT
  have hconst : ((w570875 A d : ℕ) : ℝ) = (w923415 A d 0 : ℝ) := rfl
  have h7 : 7 * w372971 W ≤ 14 * (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d := by
    calc 7 * w372971 W
        ≤ 7 * ((2 * ∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d) := by gcongr
      _ = 14 * (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d := by ring
  rw [hconst]
  linarith

end w387988
