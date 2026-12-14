module
public import P.M36319

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606

theorem w959119 : w864935 := by
  intro K _ k y hsum hy
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy (funext h)
  let P : Finset (Fin k) → Prop := fun I => I.Nonempty ∧ (∀ i ∈ I, y i ≠ 0) ∧ ∑ i ∈ I, y i = 0
  have h₀ : P (Finset.univ.filter fun i => y i ≠ 0) := by
    refine ⟨⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩,
      fun i hi => (Finset.mem_filter.mp hi).2, ?_⟩
    rw [Finset.sum_filter_ne_zero]
    exact hsum
  obtain ⟨I, hI, w159613⟩ := Finset.exists_min_image (Finset.univ.filter P) Finset.card
    ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩⟩
  obtain ⟨w214098, w695231, w874610⟩ := (Finset.mem_filter.mp hI).2
  refine ⟨I, ?_, w695231, w874610, ?_⟩
  · by_contra h
    obtain ⟨i, rfl⟩ : ∃ i, I = {i} := Finset.card_eq_one.mp (by have := w214098.card_pos; omega)
    rw [Finset.sum_singleton] at w874610
    exact w695231 i (Finset.mem_singleton_self i) w874610
  · intro J w513829 w173942 w991220
    have hJP : P J := ⟨w173942, fun i hi => w695231 i (w513829.subset hi), w991220⟩
    have h₁ := w159613 J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJP⟩)
    have h₂ := Finset.card_lt_card w513829
    omega

end w439130.v447140.v804606
