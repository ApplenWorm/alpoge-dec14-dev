module
public import P.M37437
public import P.M63948

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial NumberField Height Module

private lemma w109777 (g : ℕ) (hg : 2 ≤ g) :
    ((g * w277345 g - 2 : ℕ) : ℝ) = (g : ℝ) * w277345 g - 2 := by
  have h2 : 2 ≤ g * w277345 g := by
    have : 1 ≤ w277345 g := by unfold w277345; omega
    nlinarith
  push_cast [h2]
  ring

theorem w981942 (hθ : w491654) (hS : w986477)
    (hA : w422490) (hR : w134122) : w920090 := by
  intro g hg
  obtain ⟨M₀, w140021, w753458⟩ := hθ g hg
  refine ⟨M₀, w140021, fun M hM hdvd ε hε => ?_⟩
  obtain ⟨𝒞, b, w112154, w123472⟩ := w753458 M hM hdvd
  obtain ⟨D, hD⟩ := hA 𝒞 g M w112154
  have hg0 : 0 < g := by omega
  have hC : ∀ d : ℕ, ∃ C : ℝ,
      𝒞.w738372 g (g * w277345 g - 2) (D * d) ε fun D _ => g * D + C :=
    fun d => hS 𝒞 g (g * w277345 g - 2) b hg0 w123472 (D * d) ε hε
  choose C w155199 using hC
  refine ⟨fun d => d * C d, ?_⟩
  intro τ hτ L L' _ _ _ _ _ i y w hy hw
  obtain ⟨w239930, w154039, value, c, hc, w107972⟩ := w112154.2
  obtain ⟨-, -, ⟨f₀, hf₀⟩, w716797⟩ := w107972 τ hτ
  have w758730 : ∃ f, w593078 M τ f ≠ 0 := by
    refine ⟨w154039 f₀, fun h => hf₀ ?_⟩
    rw [w716797 f₀, h, mul_zero]
  have hy' : w046480 (i.comp (algebraMap L L')) (w667951 M τ) y := by
    obtain ⟨κ, hκ⟩ := hy
    exact ⟨κ, by rw [hκ]; rfl⟩
  obtain ⟨L'', _, _, _, i'', w693887, w322887, y'', κ, hi'', w795580, hκ, hy0, hrel, hΔ, hW⟩ :=
    hD τ hτ w758730 L (i.comp (algebraMap L L')) y hy'
  obtain ⟨w265123, w880153⟩ := hw
  have w426643 : w265123 ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf⟩ := w758730
    exact hf (by rw [w880153]; simp)
  set w₁ : 𝒞.Φ → L'' := fun f => aeval (𝒞.w071940 (y ∘ w693887) y'') (𝒞.W f) with hw₁
  have w656810 : w274347 L w₁ = w274347 L w := by
    refine hR L L'' L' 𝒞.Φ (Frame g M) i'' i w322887 w₁ w (κ * w265123) hi'' (mul_ne_zero hκ w426643) ?_
    intro f
    rw [hw₁, hW f, w880153]
    simp [mul_assoc]
  set d := finrank ℚ L with hd
  have w372449 : (0 : ℝ) < d := by
    rw [hd]; exact_mod_cast Module.finrank_pos
  have w125541 : finrank ℚ L'' = d * finrank L L'' := (Module.finrank_mul_finrank ℚ L L'').symm
  have w237745 : finrank ℚ L'' ≤ D * d := by
    rw [w125541, mul_comm D]
    exact Nat.mul_le_mul_left _ w795580
  have w846707 : y ∘ w693887 ≠ 0 := by
    intro h
    apply hy0
    funext a
    have := congrFun h (w693887.symm a)
    simpa using this
  have hB := w155199 d L L'' w237745 (y ∘ w693887) y'' hrel hΔ w846707
  rw [logHeight_comp_equiv] at hB
  beta_reduce at hB
  rw [← hd, ← hw₁] at hB
  have w899510 : w274347 L w₁ = logHeight w₁ / finrank L L'' := rfl
  have key : (g : ℝ) * w274347 L w₁ =
      d * ((g : ℝ) * logHeight w₁ / finrank ℚ L'') := by
    have w973598 : (0 : ℝ) < finrank L L'' := by exact_mod_cast Module.finrank_pos
    rw [w899510, w125541]
    push_cast
    field_simp
  rw [← w656810, key]
  change _ ≤ _ + (d : ℝ) * C d
  have hB' := mul_le_mul_of_nonneg_left hB w372449.le
  have w354342 : (d : ℝ) * ((((g * w277345 g - 2 : ℕ) : ℝ) + ε) * logHeight y / d +
      ((g : ℝ) * (Real.log |(discr L : ℝ)| / d) + C d)) =
      (((g * w277345 g - 2 : ℕ) : ℝ) + ε) * logHeight y + g * Real.log |(discr L : ℝ)| +
        d * C d := by
    field_simp
    ring
  rw [w354342, w109777 g hg] at hB'
  linarith

end w439130.w611278
