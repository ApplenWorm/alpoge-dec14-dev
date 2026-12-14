module
public import P.M13264
public import P.M34248

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module

theorem w428371 {L : Type} [Field L] [NumberField L] {ρ j₁ j₂ : L}
    {p N A : ℕ} {g : HeightOneSpectrum (𝓞 L) → ℝ} (hN : 0 < N)
    (hg : ∀ w, 0 ≤ g w) (w169087 : ∀ w, w100872 p A N ρ j₁ j₂ w (g w)) :
    (N : ℝ) * ∑ᶠ w, g w * log (Ideal.absNorm w.asIdeal : ℝ) ≤
      ∑ᶠ w, (w698702 w ρ : ℝ) * log (Ideal.absNorm w.asIdeal : ℝ) +
        (A / p : ℝ) * (∑ᶠ w, max 0 (-(w698702 w j₁ : ℝ)) * log (Ideal.absNorm w.asIdeal : ℝ) +
          ∑ᶠ w, max 0 (-(w698702 w j₂ : ℝ)) * log (Ideal.absNorm w.asIdeal : ℝ)) := by
  classical
  set S : Finset (HeightOneSpectrum (𝓞 L)) :=
    ((w752128 ρ).union ((w752128 j₁).union
      (w752128 j₂))).toFinset with hS
  have hoff : ∀ w, w ∉ S → w698702 w ρ = 0 ∧ w698702 w j₁ = 0 ∧ w698702 w j₂ = 0 := by
    intro w hw
    simp only [hS, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or,
      not_not] at hw
    exact hw
  have hg0 : ∀ w, w ∉ S → g w = 0 := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := hoff w hw
    have h := w169087 w
    simp only [w100872, w642484, h1, h2, h3, Int.cast_zero, min_self, add_zero,
      mul_zero, zero_add] at h
    have w128625 : (0 : ℝ) < N := by exact_mod_cast hN
    have : g w ≤ 0 := by nlinarith [hg w]
    exact le_antisymm this (hg w)
  have hsupp : ∀ f : HeightOneSpectrum (𝓞 L) → ℝ, (∀ w, w ∉ S → f w = 0) →
      Function.support f ⊆ (S : Set _) := by
    intro f hf w hw
    by_contra h
    exact hw (hf w h)
  rw [finsum_eq_sum_of_support_subset _ (hsupp _ fun w hw => by simp [hg0 w hw]),
    finsum_eq_sum_of_support_subset _ (hsupp _ fun w hw => by simp [(hoff w hw).1]),
    finsum_eq_sum_of_support_subset _ (hsupp _ fun w hw => by simp [(hoff w hw).2.1]),
    finsum_eq_sum_of_support_subset _ (hsupp _ fun w hw => by simp [(hoff w hw).2.2]),
    Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  have hl := (w374783 w).le
  have h := w169087 w
  simp only [w100872, w642484] at h
  have hm : ∀ a : ℝ, min 0 a = -max 0 (-a) := fun a => by
    rcases le_total 0 a with ha | ha
    · rw [min_eq_left ha, max_eq_left (neg_nonpos.mpr ha), neg_zero]
    · rw [min_eq_right ha, max_eq_right (neg_nonneg.mpr ha), neg_neg]
  rw [hm, hm] at h
  have hc : (0 : ℝ) ≤ (A / p : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h hl]

end w387988
