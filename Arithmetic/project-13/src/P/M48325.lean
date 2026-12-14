import P.M94441
import P.M66599

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v973332
open w357961 w357961.w075803 w439130.E

theorem w802614 : w985487 := by
  intro σ τ _ Z Z' π h f
  unfold w932892 at h ⊢
  refine le_trans (w016296.w344807 fun ω hω => ?_) h
  obtain ⟨β, hβ⟩ := hω
  by_contra hc
  push_neg at hc
  exact hβ (congrArg (f β) (funext hc))

theorem w250588 : w811451 := by
  intro X x π h
  obtain ⟨hl, ht⟩ := h
  have key := w432948 (w682678.map X) (w631431 x) {y : ℤ | Real.exp x < |(y : ℝ)|}
  rw [map_measureReal_apply (w208564 hl) MeasurableSet.of_discrete,
      measureReal_def (w631431 _),
    w594725.w933018, ENNReal.toReal_zero, sub_zero] at key
  exact ((le_abs_self _).trans key).trans ht

theorem w968128 : w663265 := by
  intro σ _ Z Z' π h
  unfold w932892 at h ⊢
  refine le_trans (w016296.w344807 fun ω hω => ?_) h
  obtain ⟨α, hα⟩ := hω
  exact ⟨α, Ne.symm hα⟩

theorem w983391 : w527799 := by
  intro σ _ Z Z' Z'' π π' h h'
  unfold w932892 at h h' ⊢
  refine le_trans ?_ (add_le_add h h')
  refine le_trans (w016296.w344807
      (B := fun ω => (∃ α, Z α ω ≠ Z' α ω) ∨ ∃ α, Z' α ω ≠ Z'' α ω)
    fun ω hω => ?_) ?_
  · obtain ⟨α, hα⟩ := hω
    by_cases h1 : Z α ω = Z' α ω
    · exact Or.inr ⟨α, h1 ▸ hα⟩
    · exact Or.inl ⟨α, h1⟩
  · exact measureReal_union_le (μ := w682678) {ω | ∃ α, Z α ω ≠ Z' α ω} {ω | ∃ α, Z' α ω ≠ Z'' α ω}

theorem w875376 : w267573 := by
  intro σ _ _ q _ Z E p p' h hp
  exact ⟨h.1, h.2.trans hp⟩

end w439130.E.v973332
