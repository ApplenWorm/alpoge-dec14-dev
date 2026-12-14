import P.M36406

noncomputable section

namespace w439130.w893729.Inter

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem w559340 : w345641 := by
  intro k hF hP hG L Ω F _ _ _ _ _ _ t ht ι _ s hs0 Z w512847
  have hC := k.w482450
  have := ht.v951725
  obtain ⟨Φ, hs⟩ := w549987 hs0
  obtain ⟨-, -, -, w816711, -⟩ := hF L Ω F t ht ι s hs0
  obtain ⟨Z₁, a1, a2⟩ := hG L Ω F t ht ι s hs0 Φ ∅ hs
  obtain ⟨l₁, h₁⟩ := hP L ι (Z ∪ Z₁) (by simp [w512847, a1])
  obtain ⟨⟨n₁, -⟩, -⟩ := a2 l₁ fun z hz => h₁ z (Finset.mem_union_right _ hz)
  obtain ⟨Z₂, w747348, w583709⟩ := hG L Ω F t ht ι s hs0 Φ (w095070 Ω s (w493449 Ω s l₁)).support hs
  obtain ⟨l₂, h₂⟩ := hP L ι Z₂ w747348
  obtain ⟨⟨n₂, m₂, -⟩, hd⟩ := w583709 l₂ h₂
  have p₂ := (w816711 _ n₂).2.1 m₂
  by_cases h0 : w095070 Ω s (w493449 Ω s l₁) = 0
  · exact ⟨l₁, fun z hz => h₁ z (Finset.mem_union_left _ hz), n₁, fun y => by simp [h0]⟩
  have hu0 := div_ne_zero n₁ n₂
  have hu : ∀ y : w877358 Ω F, y.v121985 (w493449 Ω s l₁ / w493449 Ω s l₂) =
      w095070 Ω s (w493449 Ω s l₁) y - w095070 Ω s (w493449 Ω s l₂) y := fun y => by
    simp [w095070, y.w620740 hC.w633397 n₁ n₂, v432712 hC.w907986 n₁, v432712 hC.w907986 n₂]
  have hc0 : ∀ (y : w877358 Ω F) (c : Ω), y.v121985 (algebraMap Ω F c) = 0 := fun y c => by
    rcases eq_or_ne c 0 with rfl | h
    · rw [map_zero, y.v511322]
    · exact hC.w041664 Ω F y c h
  have hnc : ∀ c, w493449 Ω s l₁ / w493449 Ω s l₂ ≠ algebraMap Ω F c := fun c h => h0 (Finsupp.ext fun y => by
    by_contra hy
    have := hu y
    rw [h, hc0, hd y (Finsupp.mem_support_iff.2 hy), sub_zero] at this
    exact hy this.symm)
  obtain ⟨D, hD⟩ := hC.w348956 Ω F _ hnc
  let X : Frame Ω F := ⟨_, D, hD⟩
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((Z.image fun z => l₁ ⬝ᵥ z / l₂ ⬝ᵥ z) ∪
    (X.K.support.image fun y => y.val X.x).preimage (algebraMap L Ω) (algebraMap L Ω).injective.injOn)
  have e : w493449 Ω s (l₁ - c • l₂) = (X.x - w220534 Ω c) * w493449 Ω s l₂ := by
    rw [sub_mul, div_mul_cancel₀ _ n₂]
    simp [w493449, w220534, sub_mul, Finset.mul_sum, mul_assoc]
  have hx := sub_ne_zero.2 (hnc (algebraMap L Ω c))
  refine ⟨l₁ - c • l₂, fun z hz h => hc (Finset.mem_union_left _ (Finset.mem_image.2 ⟨z, hz, ?_⟩)),
    e ▸ mul_ne_zero hx n₂, fun y => ?_⟩
  · rw [sub_dotProduct, smul_dotProduct, sub_eq_zero, smul_eq_mul] at h
    have := h₁ z (Finset.mem_union_left _ hz)
    rw [h] at this ⊢
    exact mul_div_cancel_right₀ _ (right_ne_zero_of_mul this)
  have e1 : w095070 Ω s (w493449 Ω s (l₁ - c • l₂)) y = y.v121985 (X.x - w220534 Ω c) + w095070 Ω s (w493449 Ω s l₂) y := by
    rw [e, w095070, w095070, Finsupp.add_apply, Finsupp.add_apply, v432712 hC.w907986 (mul_ne_zero hx n₂),
      v432712 hC.w907986 n₂, hC.w633397 Ω F y _ _ hx n₂, add_assoc]
  rw [e1]
  rcases (show (0 : ℤ) ≤ _ from p₂ y).eq_or_lt with h | h
  · by_contra h1
    have h2 := (k.w702554 Ω F X y).2.2 1 (-algebraMap L Ω c) one_ne_zero
    rw [one_smul, map_neg, ← sub_eq_add_neg] at h2
    refine hc (Finset.mem_union_right _ (Finset.mem_preimage.2 (Finset.mem_image.2 ⟨y, Finsupp.mem_support_iff.2 ?_,
      y.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (Or.inr ?_)⟩)))
    · unfold w220534 at h1
      omega
    · unfold w220534 at h1
      omega
  · have h1 : w095070 Ω s (w493449 Ω s l₁) y = 0 := by_contra fun h' => h.ne' (hd y (Finsupp.mem_support_iff.2 h'))
    have h2 := hu y
    rw [sub_eq_add_neg, w220534, ← map_neg, y.w762136 hC hu0 (by rw [hc0]; omega)]
    omega

end w439130.w893729.Inter
