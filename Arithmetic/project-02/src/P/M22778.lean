import P.M09847

noncomputable section

namespace w439130.w893729.v010040

open Module w902588 NumberField w848704 Polynomial Val
open scoped NNReal Classical

theorem w717793 : w476077 := by
  intro w333706 w204204 F K _ _ _ _ _ _ n C X Y g ν l hX hY hC
  obtain ⟨G, T, h1, h2⟩ := hC
  obtain ⟨hc0, hD, hw⟩ := (w204204 K X).2.2 Y
  have hcR : C.v542217 F (Y.D X.x) := fun γ hγ => by rw [(w333706 F K n C).1 Y hY γ X.x, hX γ hγ]
  refine ⟨fun w j => G w j * Y.D X.x ^ w, T, fun w w503105 => ⟨(hw w).2.2 _ (G w) (h1 w w503105).1, fun j γ hγ => by
    rw [map_mul, map_pow, (h1 w w503105).2 j γ hγ, hcR γ hγ]⟩, fun v w573381 => ?_⟩
  obtain ⟨hA, hB⟩ := h2 v w573381
  refine ⟨fun w w503105 a U ha w350689 => ?_, fun V hV => ?_⟩
  · obtain ⟨V, hV, hU⟩ := hA w w503105 a U ha w350689
    refine ⟨V, hV, fun u hu => ?_⟩
    have hs : ∑ j, a j • (G w j * Y.D X.x ^ w) = (∑ j, a j • G w j) * Y.D X.x ^ w := by
      rw [Finset.sum_mul]; congr 1; funext j; rw [smul_mul_assoc]
    have e : (Y.D u / u) ^ w / ∑ j, a j • (G w j * Y.D X.x ^ w) = (X.D u / u) ^ w / ∑ j, a j • G w j := by
      rw [hD u, hs, mul_div_assoc, mul_pow, mul_comm (Y.D X.x ^ w),
        mul_div_mul_right _ _ (pow_ne_zero w hc0)]
    rw [e]; exact hU u hu
  · obtain ⟨θ, w965683, w257143, w594300, w437934⟩ := hB V hV
    have w831488 := (hw 1).2.1 _ θ w257143
    rw [pow_one] at w831488
    refine ⟨θ * Y.D X.x, mul_ne_zero w965683 hc0, w831488, fun w w503105 j => ?_, fun hT => ?_⟩
    · rw [mul_pow, mul_div_mul_right _ _ (pow_ne_zero w hc0)]; exact w594300 w w503105 j
    · obtain ⟨h3, h4⟩ := w437934 hT
      refine ⟨fun w w503105 j => ?_, fun j hj => (hw 2).2.1 _ _ (h4 j hj)⟩
      rw [mul_pow, mul_div_mul_right _ _ (pow_ne_zero w hc0)]; exact h3 w w503105 j

end w439130.w893729.v010040
