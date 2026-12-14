module
public import P.M17961

public section

namespace w439130.w611278.v100749

variable {ι B κ : Type*}

private lemma w648119 [Fintype ι] [LinearOrder ι] [CommRing B]
    {vertex : (ι → ℤ) → ι} {c : Finset ι → κ → w529999 ι B} {K : Finset ι} {l : κ}
    {a : ι → ℤ} (ha : a ∈ (w732006 vertex c K l).coeff.support) :
    vertex a ∉ K ∧ a ∈ (c (insert (vertex a) K) l).coeff.support := by
  rw [Finsupp.mem_support_iff] at ha ⊢
  simp only [w732006, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.onFinset_apply] at ha
  by_cases w573381 : vertex a ∈ K
  · simp [w573381] at ha
  · exact ⟨w573381, fun h0 => ha (by simp [w573381, h0])⟩

private lemma w002118 (i₀ : ι) {a : ι → ℤ} (h : ∃ i, 0 ≤ a i) :
    0 ≤ a (w795137 i₀ a) := by
  simpa [w795137, h] using h.choose_spec

theorem w612978 : w947641 := by
  intro ι B κ _ _ _ i₀ n μ c hc hμ hneg
  refine ⟨⟨fun K hK => ?_, fun K l a ha i hi => ?_⟩, fun K l a ha => ?_⟩
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 hK
    obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.2 (AddMonoidAlgebra.coeff_eq_zero.not.2 hl)
    obtain ⟨w573381, ha⟩ := w648119 ha
    have hcard := hc.card_eq (insert (w795137 i₀ a) K) fun h0 => by simp [h0] at ha
    rw [Finset.card_insert_of_notMem w573381] at hcard
    omega
  · obtain ⟨-, ha⟩ := w648119 ha
    by_cases hiv : i = w795137 i₀ a
    · exact hiv ▸ w002118 i₀ (hneg _ l a ha)
    · exact hc.w658189 _ l a ha i (by simp [hiv, hi])
  · exact hμ _ l a (w648119 ha).2

end w439130.w611278.v100749
