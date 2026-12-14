module
public import P.M00268

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial NumberField Height Module

private lemma Cone.w016848.mono' {𝒞 : Cone} {s N : ℕ} (h : 𝒞.w016848 s) (hsN : s ≤ N) :
    𝒞.w016848 N := by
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

private lemma w109777 (g : ℕ) (hg : 2 ≤ g) :
    ((g * w277345 g - 2 : ℕ) : ℝ) = (g : ℝ) * w277345 g - 2 := by
  have h2 : 2 ≤ g * w277345 g := by
    have : 1 ≤ w277345 g := by unfold w277345; omega
    nlinarith
  push_cast [h2]
  ring

private lemma w838928 : Computable w277345 := by
  have h : Primrec (fun g : ℕ => g * (g + 1) / 2 + 1 + 2 * (g + 1)) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_div.comp (Primrec.nat_mul.comp Primrec.id Primrec.succ) (Primrec.const 2))
        (Primrec.const 1))
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.succ)
  exact h.to_comp

private def w427031 (s b : ℕ → ℕ → ℕ) (p₀ : ℕ → ℕ → ℕ → ℕ) (F : ℕ → ℕ) (g M d : ℕ) : ℕ :=
  s g M + g + (g * w277345 g - 2) + b g M + p₀ g M (F (s g M) * d)

private lemma w542562 (A B E P Q : ℕ) :
    A ≤ A + B + E + P + Q ∧ B ≤ A + B + E + P + Q ∧ E ≤ A + B + E + P + Q ∧
      P ≤ A + B + E + P + Q ∧ Q ≤ A + B + E + P + Q := by
  omega

private lemma w362458 {s b : ℕ → ℕ → ℕ} {p₀ : ℕ → ℕ → ℕ → ℕ} {F : ℕ → ℕ}
    (hs : Computable₂ s) (hb : Computable₂ b)
    (hp₀ : Computable (fun x : ℕ × ℕ × ℕ => p₀ x.1 x.2.1 x.2.2)) (hF : Computable F)
    {α : Type} [Primcodable α] {g M d : α → ℕ} (hg : Computable g) (hM : Computable M)
    (hd : Computable d) :
    Computable (fun a => w427031 s b p₀ F (g a) (M a) (d a)) := by
  have w081924 : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have hsub : Computable₂ ((· - ·) : ℕ → ℕ → ℕ) := Primrec.nat_sub.to_comp
  have hsg : Computable (fun a => s (g a) (M a)) := hs.comp hg hM
  have hD : Computable (fun a => F (s (g a) (M a)) * d a) := hmul.comp (hF.comp hsg) hd
  have hp : Computable (fun a => p₀ (g a) (M a) (F (s (g a) (M a)) * d a)) :=
    hp₀.comp (hg.pair (hM.pair hD))
  have he : Computable (fun a => g a * w277345 (g a) - 2) :=
    hsub.comp (hmul.comp hg (w838928.comp hg)) (Computable.const 2)
  exact w081924.comp (w081924.comp (w081924.comp (w081924.comp hsg hg) he) (hb.comp hg hM)) hp

theorem w886475 : w421168 := by
  rintro ⟨M₀, s, b, p₀, w140021, hs, hb, hp₀, hθ⟩ ⟨w779472, hCs, hS⟩ ⟨F, hF, hA⟩ hR
  refine ⟨M₀, fun g n M d => d * w779472 (w427031 s b p₀ F g M d) (F (s g M) * d) n, w140021, ?_, ?_⟩
  · have hg : Computable (fun x : ℕ × ℕ × ℕ × ℕ => x.1) := Computable.fst
    have hn : Computable (fun x : ℕ × ℕ × ℕ × ℕ => x.2.1) := Computable.fst.comp Computable.snd
    have hM : Computable (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hd : Computable (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
    have hN := w362458 hs hb hp₀ hF hg hM hd
    have hD : Computable (fun x : ℕ × ℕ × ℕ × ℕ => F (s x.1 x.2.2.1) * x.2.2.2) :=
      hmul.comp (hF.comp (hs.comp hg hM)) hd
    exact hmul.comp hd (hCs.comp (hN.pair (hD.pair hn)))
  intro g hg
  obtain ⟨hpos, w753458⟩ := hθ g hg
  refine ⟨hpos, fun M hM hdvd n => ?_⟩
  obtain ⟨𝒞, w112154, hsize, w123472⟩ := w753458 M hM hdvd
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
    hA 𝒞 g M (s g M) w112154 hsize τ hτ w758730 L (i.comp (algebraMap L L')) y hy'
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
  have w237745 : finrank ℚ L'' ≤ F (s g M) * d := by
    rw [w125541, mul_comm (F (s g M))]
    exact Nat.mul_le_mul_left _ w795580
  have w846707 : y ∘ w693887 ≠ 0 := by
    intro h
    apply hy0
    funext a
    have := congrFun h (w693887.symm a)
    simpa using this
  obtain ⟨h1, h2, h3, h4, h5⟩ := w542562 (s g M) g (g * w277345 g - 2) (b g M)
    (p₀ g M (F (s g M) * d))
  have hB := hS 𝒞 g (g * w277345 g - 2) (b g M) (w427031 s b p₀ F g M d) (p₀ g M)
    (hsize.mono' h1) hg0 h2 h3 h4 w123472 (F (s g M) * d) n h5 L L'' w237745 (y ∘ w693887) y'' hrel hΔ w846707
  rw [logHeight_comp_equiv] at hB
  beta_reduce at hB
  rw [← hd, ← hw₁] at hB
  set K : ℝ := (w779472 (w427031 s b p₀ F g M d) (F (s g M) * d) n : ℝ) with hK
  have w899510 : w274347 L w₁ = logHeight w₁ / finrank L L'' := rfl
  have key : (g : ℝ) * w274347 L w₁ =
      d * ((g : ℝ) * logHeight w₁ / finrank ℚ L'') := by
    have w973598 : (0 : ℝ) < finrank L L'' := by exact_mod_cast Module.finrank_pos
    rw [w899510, w125541]
    push_cast
    field_simp
  rw [← w656810, key]
  change _ ≤ _ + ((d * w779472 (w427031 s b p₀ F g M d) (F (s g M) * d) n : ℕ) : ℝ)
  push_cast
  rw [← hK]
  have hB' := mul_le_mul_of_nonneg_left hB w372449.le
  have w354342 : (d : ℝ) * ((((g * w277345 g - 2 : ℕ) : ℝ) + 1 / (n + 1 : ℝ)) * logHeight y / d +
      ((g : ℝ) * (Real.log |(discr L : ℝ)| / d) + K)) =
      (((g * w277345 g - 2 : ℕ) : ℝ) + 1 / (n + 1 : ℝ)) * logHeight y +
        g * Real.log |(discr L : ℝ)| + d * K := by
    field_simp
    ring
  rw [w354342, w109777 g hg] at hB'
  linarith

end w439130.w611278
