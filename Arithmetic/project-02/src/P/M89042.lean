module
public import P.M12133

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130
open w357961 NumberField

theorem w564211 (d : ℕ) : 4 * ((d : ℝ) + 1) ^ 3 ≤ (w066321 d : ℝ) := by
  unfold w066321
  push_cast
  have : 0 ≤ ((d : ℝ) + 1) ^ 3 := by positivity
  linarith

theorem w552806 (d : ℕ) : 2 * ((d : ℝ) + 1) ≤ (w066321 d : ℝ) := by
  unfold w066321
  push_cast
  have h1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h2 : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ 3 := le_self_pow₀ h1 (by norm_num)
  linarith

theorem w075357 : w712963 := by
  intro w830589 hMin w976504 w833363 F _ _ d hd
  have hX : 0 ≤ w959740 F := zero_le_one.trans (w435928 F)
  obtain ⟨θ, w795580, hθ⟩ := w830589 F d hd
  obtain ⟨f, w295639, hfd, w432456, hind, w604654⟩ := hMin F d θ hd w795580 hθ
  obtain ⟨Δ, w713276, w358853, w714124, w721131⟩ := w976504 F d θ f hd w295639 hfd w432456 hind hθ
  choose c hc using w721131
  have huniq : ∀ v w : Fin d → ℤ,
      ∑ a : Fin d, v a • θ ^ (a : ℕ) = ∑ a : Fin d, w a • θ ^ (a : ℕ) → v = w := by
    intro v w h
    have h0 : ∑ a : Fin d, (v - w) a • θ ^ (a : ℕ) = 0 := by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self]
    funext a
    have := Fintype.linearIndependent_iff.1 hind (v - w) h0 a
    simpa [sub_eq_zero] using this
  have w081924 : ∀ x y : 𝓞 F, c (x + y) = c x + c y := by
    intro x y
    apply huniq
    rw [← hc (x + y)]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [← hc x, ← hc y, mul_add]
  let co : 𝓞 F →+ (Fin d → ℤ) := AddMonoidHom.mk' c w081924
  have w734129 : ∀ x, co x = c x := fun _ => rfl
  refine ⟨θ, f, Δ, co, ?_⟩
  exact
    { rank := hd
      monic := w295639
      w351132 := hfd
      root := w432456
      indep := hind
      w096180 := w358853
      ne := w713276
      w870490 := le_trans w714124 (mul_le_mul_of_nonneg_right (w564211 d) hX)
      w769716 := w604654
      hθ := le_trans hθ (mul_le_mul_of_nonneg_right (w552806 d) hX)
      coord := fun x => by rw [w734129]; exact hc x
      w292465 := fun x a => by
        rw [w734129]
        exact w833363 F d θ f Δ hd w295639 hfd w432456 hind hθ w713276 w714124 x (c x) (hc x) a }

end w439130
