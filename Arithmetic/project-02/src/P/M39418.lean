import P.M98742
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

theorem w170612 : w536652 := by
  intro k hC hH hD hN hV L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE K _ _ _ _ hK B hI n d z e hd hz w362547 m1 w066881 w894543
  have w544947 := k.w453110 hb
  obtain ⟨⟨w702372, l1⟩, hh⟩ := hH L Ω F t hb hg ρ r E η ξ hE
  obtain ⟨⟨s0, s1⟩, ⟨w586492, g1⟩, -⟩ := hh n d hd
  obtain ⟨c1, c2, w915672⟩ := hN L Ω F t hb hg ρ r E η ξ hE K hK B hI
  have hn : (0 : ℝ) < finrank Ω⟮E.X.x⟯ F := by exact_mod_cast (hC L Ω F t hb hg ρ r E η ξ hE).2.1
  have dot := hD L Ω F t hb hg ρ r E η ξ hE K hK B hI n d hd
  have d1 := dot _ _ _ z w586492 g1 hz m1
  have d2 := dot _ _ _ 0 s0 s1 w702783 w066881
  have d3 := dot _ _ _ 0 w702372 l1 w702783 w894543
  rw [w544947.w327158.v665726] at d2 d3
  have w301740 : ∀ (ι : Type) [Fintype ι] (s : ι → K), s ≠ 0 → w081366 L Ω B (v500975 s) := fun ι _ s hs => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
    rw [v500975, dif_pos ⟨s i, by simp, hi⟩]
    exact hI.w301740 _
  have w161210 : ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → w081366 L Ω B (v500975 (algebraMap F K ∘ s)) := fun ι _ s hs =>
    w301740 _ _ fun h => hs (funext fun i => by simpa using congrFun h i)
  have hf : w081366 L Ω B (v892529 K t) := w301740 _ _ (Function.ne_iff.2 ⟨0, by simp⟩)
  have w396564 : B (w930378 K d) (v516306 t K E d) = 0 :=
    le_antisymm (hI.symm _ _ ▸ nonpos_of_mul_nonpos_right d2 hn) (w161210 _ _ s0 _ w362547)
  have lF : B (v500975 (algebraMap F K ∘ fun q : E.l => q.1)) (v516306 t K E d) = 0 :=
    le_antisymm (hI.symm _ _ ▸ nonpos_of_mul_nonpos_right d3 hn) (w161210 _ _ w702372 _ w362547)
  have w461042 : B (v892529 K t) (v516306 t K E d) = 0 := by
    have f1 := (hI.w482450 F _ rfl _ _ s0).fibre
    have f2 := (hI.w482450 F _ rfl _ _ w586492).fibre
    rw [s1, v211053.w276862, k.w482450.w350606] at f1
    rw [g1, v211053.w276862, k.w482450.w350606] at f2
    refine mul_left_cancel₀ hn.ne' ?_
    rw [v516306, map_sub, map_add, mul_sub, mul_add, w915672, w930378, f1, f2]
    push_cast
    ring
  have w441269 : B (w809109 t K E) (v516306 t K E d) = 0 := by
    rw [w809109, LinearMap.map_smul₂, LinearMap.map_sub₂, LinearMap.map_smul₂, lF, w461042]
    simp
  have hχ : (0 : ℝ) < 2 * w236986 Ω F - 2 := by
    have : (2 : ℝ) ≤ w236986 Ω F := by exact_mod_cast hg
    linarith
  obtain ⟨C, hC'⟩ := k.family L Ω F t hb E.X
  refine ⟨fun N hN' => ?_, c1, c2, (mul_pos_iff_of_pos_left hn).1 (w915672 ▸ hχ), ?_, w461042, ?_, w441269, ?_⟩
  · rw [LinearMap.map_add₂, LinearMap.map_smul₂]
    exact add_nonneg (w161210 _ _ s0 _ hN') (smul_nonneg (Nat.cast_nonneg e) (hf _ hN'))
  · exact nonneg_of_mul_nonneg_right
      ((k.positivity L Ω F t hb hg C).1.trans (hV L Ω F t hb hg ρ r E η ξ hE K hK B hI C hC')) hn
  · rw [LinearMap.map_add₂, LinearMap.map_smul₂, w396564, w461042]
    simp
  · have : B (v516306 t K E d) (v516306 t K E d) = -B (v516306 t K E d) (v500975 (algebraMap F K ∘ fun i : d => i.1.g.2)) := by
      nth_rewrite 2 [v516306]
      rw [map_sub, map_add, hI.symm _ (w930378 K d), hI.symm _ (w809109 t K E), w396564, w441269]
      ring
    rw [this, neg_le_neg_iff, le_div_iff₀' hn]
    exact d1

end w439130.w893729.v024315
