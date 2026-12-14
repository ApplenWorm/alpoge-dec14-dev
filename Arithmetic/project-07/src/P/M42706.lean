module
public import P.M46181

@[expose] public section

noncomputable section

namespace w439130.w203918

open NumberField IsDedekindDomain Real

private lemma w620968 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    w698702 v (0 : F) = 0 := by
  simp [w698702]

private lemma w065906 {F : Type} [Field F] [NumberField F] (x : F) :
    (∑ᶠ w : FinitePlace F, log⁺ (w x)) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w x) :=
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) (posLog_nonneg)
  linarith

theorem w213645 (h : w503695) : w667333 := by
  intro F _ _ x
  by_cases hx : x = 0
  · subst hx
    simp only [w620968, Int.cast_zero, neg_zero, max_self, zero_mul, finsum_zero]
    exact Height.zero_le_logHeight₁ _
  · calc (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (-(w698702 v x : ℝ)) * w370835 v)
        = ∑ᶠ v : HeightOneSpectrum (𝓞 F),
            log⁺ (FinitePlace.equivHeightOneSpectrum.symm v x) :=
          finsum_congr fun v ↦ (h F v x hx).symm
      _ = ∑ᶠ w : FinitePlace F, log⁺ (w x) :=
          finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun w ↦ log⁺ (w x))
      _ ≤ Height.logHeight₁ x := w065906 x

end w439130.w203918
