module
public import P.M55670

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial NumberField Height Module

private lemma Cone.w016848.w586612 {𝒞 : Cone} {s N : ℕ} (h : 𝒞.w016848 s)
    (hsN : s ≤ N) : 𝒞.w016848 N := by
  have w512847 : (s : ℤ) ≤ N := by exact_mod_cast hsN
  obtain ⟨w083519, q, w477261, hcard, w480907, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, w572590⟩ := h
  refine ⟨w083519, q, w477261, hcard.trans hsN,
    fun G hG => ⟨(w480907 G hG).1.trans hsN, fun a => ((w480907 G hG).2 a).trans w512847⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hsN, fun k =>
      ⟨((hq y).2.2.2 k).1.trans hsN, fun a => (((hq y).2.2.2 k).2 a).trans w512847⟩⟩,
    hθ.trans hsN, hη.trans hsN, hΦ.trans hsN, hA.trans hsN, fun y => (hwt y).trans hsN,
    hk.trans hsN, fun f => ⟨(hW f).1.trans hsN, fun a => ((hW f).2 a).trans w512847⟩,
    fun α => ⟨(hΔ α).1.trans hsN, fun a => ((hΔ α).2 a).trans w512847⟩,
    fun α i => ⟨(w572590 α i).1.trans hsN, fun a => ((w572590 α i).2 a).trans w512847⟩⟩

private lemma Cone.w016848.w257613 {𝒞 : Cone} {s : ℕ} (h : 𝒞.w016848 s) : 𝒞.k₁ ≤ s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hk, -, -, -⟩ := h
  exact hk

private lemma w730796 (g : ℕ) (hg : 2 ≤ g) :
    ((g * w277345 g - 2 : ℕ) : ℝ) = (g : ℝ) * w277345 g - 2 := by
  have h2 : 2 ≤ g * w277345 g := by
    have : 1 ≤ w277345 g := by unfold w277345; omega
    nlinarith
  push_cast [h2]
  ring

private lemma w505994 (G g k : ℕ) (hk : k ≤ G) :
    G ≤ G + g + g * G + 1 ∧ g ≤ G + g + g * G + 1 ∧ g * k - 2 ≤ G + g + g * G + 1 := by
  have : g * k ≤ g * G := Nat.mul_le_mul_left g hk
  refine ⟨by omega, by omega, by omega⟩

theorem w385786 : w422780 := by
  intro G M₀ F C hθ hS hA hR g hg
  obtain ⟨hpos, w753458⟩ := hθ g hg
  refine ⟨hpos, fun M hM hdvd n => ?_⟩
  obtain ⟨𝒞, b, hbG, w112154, hsize, w123472⟩ := w753458 M hM hdvd
  have hg0 : 0 < g := by omega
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
    hA 𝒞 g M (G (g + M)) w112154 hsize τ hτ w758730 L (i.comp (algebraMap L L')) y hy'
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
  have w237745 : finrank ℚ L'' ≤ F (G (g + M)) * d := by
    rw [w125541, mul_comm (F (G (g + M)))]
    exact Nat.mul_le_mul_left _ w795580
  have w846707 : y ∘ w693887 ≠ 0 := by
    intro h
    apply hy0
    funext a
    have := congrFun h (w693887.symm a)
    simpa using this
  have hk : w277345 g ≤ G (g + M) := w112154.1 ▸ hsize.w257613
  obtain ⟨h1, h2, h3⟩ := w505994 (G (g + M)) g (w277345 g) hk
  have hB := hS 𝒞 g (g * w277345 g - 2) b (G (g + M) + g + g * G (g + M) + 1)
    (fun _ => G (g + M)) (hsize.w586612 h1) hg0 h2 h3 (hbG.trans h1) w123472
    (F (G (g + M)) * d) n h1 L L'' w237745 (y ∘ w693887) y'' hrel hΔ w846707
  rw [logHeight_comp_equiv] at hB
  beta_reduce at hB
  rw [← hd, ← hw₁] at hB
  set K : ℝ := (C (G (g + M) + g + g * G (g + M) + 1) (F (G (g + M)) * d) n : ℝ) with hK
  have w899510 : w274347 L w₁ = logHeight w₁ / finrank L L'' := rfl
  have key : (g : ℝ) * w274347 L w₁ =
      d * ((g : ℝ) * logHeight w₁ / finrank ℚ L'') := by
    have w973598 : (0 : ℝ) < finrank L L'' := by exact_mod_cast Module.finrank_pos
    rw [w899510, w125541]
    push_cast
    field_simp
  rw [← w656810, key]
  change _ ≤ _ + ((d * C (G (g + M) + g + g * G (g + M) + 1) (F (G (g + M)) * d) n : ℕ) : ℝ)
  push_cast
  rw [← hK]
  have hB' := mul_le_mul_of_nonneg_left hB w372449.le
  have w354342 : (d : ℝ) * ((((g * w277345 g - 2 : ℕ) : ℝ) + 1 / (n + 1 : ℝ)) * logHeight y / d +
      ((g : ℝ) * (Real.log |(discr L : ℝ)| / d) + K)) =
      (((g * w277345 g - 2 : ℕ) : ℝ) + 1 / (n + 1 : ℝ)) * logHeight y +
        g * Real.log |(discr L : ℝ)| + d * K := by
    field_simp
    ring
  rw [w354342, w730796 g hg] at hB'
  linarith

end w439130.w611278
