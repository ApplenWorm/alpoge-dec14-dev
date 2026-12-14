import P.M69477

noncomputable section

namespace w439130.w893729.Inter

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F] [Fintype ι]
  [Fintype κ] {t : Ω} {s : ι → F} {s' : κ → F} {Φ : Finset F}

theorem w284972 (hP : w147839) (hG : w206673) (ht : v696127 L t) (hs : v665085 Φ s) (Y : Finset (w877358 Ω F)) :
    ∃ σ, w767388 L t Φ s σ ∧ ∀ y ∈ Y, w095070 Ω s σ y = 0 := by
  have := ht.v951725
  obtain ⟨Z, h0, w512847⟩ := hG L Ω F t ht ι s hs.1 Φ Y hs
  obtain ⟨l, hl⟩ := hP L ι Z h0
  exact ⟨_, w512847 l hl⟩

theorem Indep.le (k : w032377) (hA : w842704) (hN : v469580) (hM : v690086) (ht : v696127 L t) (hs : v665085 Φ s)
    (hs' : v665085 Φ s') {σ φ : F} (hσ : w767388 L t Φ s σ) (h0 : φ ≠ 0) (hφ : φ ∈ w169090 Ω (w574403 Ω s'))
    (hd : ∀ x, w095070 Ω s' φ x = 0 ∨ w095070 Ω s σ x = 0) : v952775 L t s s' φ ≤ v952775 L t s' s σ := by
  choose c c1 c2 w915672 using fun b => (((hA L Ω F t ht κ s' hs'.1 b).2 1).2 φ (by simpa using hφ)).1 h0
  have e := (hM L Ω F t ht ι s hs.1 Unit (fun _ => κ) (fun _ => s') (fun _ => 1) φ σ Φ (w095070 Ω s' φ) c hs
    (fun _ => hs') hσ h0 (by simp [w095070]) hd (fun b => ⟨c1 b, fun V hV a ha => ?_⟩)
    (by simpa only [c2] using (w107876 k hN ht hs'.1 h0 hφ).1)).2
  · simpa [v952775, w525959, c2] using e
  · obtain ⟨i, u, hu, e⟩ := w915672 b V hV
    rw [e, inv_smul_smul₀ (c1 b)]
    simpa [mul_div_assoc] using mul_mem hu ((ha ()).2 i)

theorem w888539 : w827898 := by
  intro k _ hA hN hM hP hG L Ω F _ _ _ _ _ _ t ht ι _ s _ κ _ s' Φ Φ' σ σ' h1 h2 h3 h4 hσ
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {s : ι → F} {s' : κ → F} {Φ Φ' σ σ'}, v665085 Φ s → v665085 Φ s' →
      v665085 Φ' s → v665085 Φ' s' → w767388 L t Φ s σ → w767388 L t Φ' s' σ' →
      (∀ y ∈ (w095070 Ω s σ).support, w095070 Ω s' σ' y = 0) → v952775 L t s' s σ = v952775 L t s s' σ' := by
    intro ι κ _ _ s s' Φ Φ' σ σ' h1 h2 h3 h4 hσ hσ' hd
    have hd' : ∀ x, w095070 Ω s' σ' x = 0 ∨ w095070 Ω s σ x = 0 := fun x =>
      or_iff_not_imp_right.2 fun h => hd x (Finsupp.mem_support_iff.2 h)
    exact le_antisymm (Indep.le k hA hN hM ht h4 h3 hσ' hσ.1 hσ.2.1 fun x => (hd' x).symm)
      (Indep.le k hA hN hM ht h1 h2 hσ hσ'.1 hσ'.2.1 hd')
  have two : ∀ σ', w767388 L t Φ' s σ' → v952775 L t s' s σ = v952775 L t s' s σ' := fun σ' hσ' => by
    obtain ⟨τ, hτ, hz⟩ := w284972 hP hG ht h2 ((w095070 Ω s σ).support ∪ (w095070 Ω s σ').support)
    exact (key h1 h2 h1 h2 hσ hτ fun y hy => hz y (Finset.mem_union_left _ hy)).trans
      (key h3 h4 h1 h2 hσ' hτ fun y hy => hz y (Finset.mem_union_right _ hy)).symm
  refine ⟨fun hσ' => ?_, two σ'⟩
  obtain ⟨τ, hτ, hz⟩ := w284972 hP hG ht h3 (w095070 Ω s' σ').support
  exact (two τ hτ).trans (key h4 h3 h4 h3 hσ' hτ hz).symm

end w439130.w893729.Inter
