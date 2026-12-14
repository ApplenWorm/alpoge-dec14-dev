import P.M26430

noncomputable section

namespace w439130.w902588.w968521

open scoped NNReal

theorem w368930 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (μ : V → ℝ≥0) (v : V) :
    w907786 Ω μ ![v] = μ v := by
  have hg : ∀ g : Matrix.SpecialLinearGroup (Fin 1) Ω, g.1 0 0 = 1 := fun g => by
    have h := g.2
    rwa [Matrix.det_fin_one] at h
  have hc : ∀ g : Matrix.SpecialLinearGroup (Fin 1) Ω,
      ∏ i, μ (∑ j, g.1 i j • (![v] : Fin 1 → V) j) = μ v := fun g => by
    simp [hg g]
  unfold w907786
  simp only [hc, ciInf_const]

end w439130.w902588.w968521

namespace w439130.w902588

open w968521

theorem w755162 : w774632 := by
  intro _ _ hSub w109318 L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν W v hW w573381 w961853
  have w477261 : Submodule.span Ω (Set.range ![v]) = Ω ∙ v := by
    rw [Set.range_unique]; rfl
  have w706694 : w092911 ν (Ω ∙ v) :=
    hSub L Ω t hb V V' V'' ν W _ hW ((Submodule.span_singleton_le_iff_mem v W).2 w573381)
  have hli : LinearIndependent Ω ![v] := linearIndependent_unique_iff.2 w961853
  obtain ⟨hs, w795580, -, -⟩ := w109318 L Ω t hb V V' V'' ν 1 ![v] (w477261 ▸ w706694) hli
  simp only [w368930] at hs w795580
  exact ⟨hs, w477261 ▸ w795580⟩

end w439130.w902588
