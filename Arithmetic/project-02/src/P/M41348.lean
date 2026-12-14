import P.M10740
import P.M03869

noncomputable section

namespace w439130.w893729.Inter

open Module w902588 IntermediateField
open scoped NNReal Classical

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] [Fintype κ] {t : Ω}

omit [Fintype ι] in
theorem v665085.mono {Φ Φ' : Finset F} {s : ι → F} (h : v665085 Φ s) (hΦ : Φ ⊆ Φ') : v665085 Φ' s :=
  ⟨h.1, fun i j => hΦ (h.2 i j)⟩

theorem w549987 {s : ι → F} (hs : s ≠ 0) : ∃ Φ, v665085 Φ s :=
  ⟨Finset.univ.image fun p : ι × ι => s p.1 / s p.2, hs,
    fun i j => Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩⟩

theorem w014566 {s : ι → F} {s' : κ → F} (hs : s ≠ 0) (hs' : s' ≠ 0) : ∃ Φ, v665085 Φ s ∧ v665085 Φ s' := by
  obtain ⟨Φ, h⟩ := w549987 hs
  obtain ⟨Φ', h'⟩ := w549987 hs'
  exact ⟨Φ ∪ Φ', h.mono Finset.subset_union_left, h'.mono Finset.subset_union_right⟩

theorem w767388.mono {Φ Φ' : Finset F} {s : ι → F} {σ : F} (h : w767388 L t Φ' s σ) (hΦ : Φ ⊆ Φ') : w767388 L t Φ s σ :=
  ⟨h.1, h.2.1, fun b => let ⟨S, M, r, h₁, h₂, h₃⟩ := h.2.2 b; ⟨S, M, r, h₁, h₂.mono hΦ, h₃⟩⟩

variable {K : Type} [Field K] [Algebra Ω K] {x : K} {B : v445937 K →ₗ[ℚ] v445937 K →ₗ[ℚ] ℝ}

theorem w890947 {s : ι → K} (hs : s ≠ 0) : ∃ T : w911996 K, T.1 = Finset.univ.image s ∧ v500975 s = Finsupp.single T 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  have h : ∃ a ∈ Finset.univ.image s, a ≠ 0 := ⟨s i, Finset.mem_image_of_mem _ (Finset.mem_univ _), hi⟩
  exact ⟨⟨_, h⟩, rfl, dif_pos h⟩

omit [Fintype ι] in
theorem w182019 {F' : Type} [Field F'] (j : F →+* F') {s : ι → F} (hs : s ≠ 0) : j ∘ s ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  exact Function.ne_iff.2 ⟨i, (map_ne_zero j).2 hi⟩

theorem w232148.v952775 (h : w232148 L t x B) (C : Sub Ω x) {s : ι → C.F} {s' : κ → C.F} {Φ : Finset C.F} {σ : C.F}
    (hs : v665085 Φ s) (hs' : v665085 Φ s') (hσ : w767388 L t Φ s σ) : finrank Ω⟮C.y⟯ C.F *
      B (v500975 (algebraMap C.F K ∘ s')) (v500975 (algebraMap C.F K ∘ s)) = Inter.v952775 L t s' s σ := by
  obtain ⟨T, hT, e⟩ := w890947 (w182019 (algebraMap C.F K) hs.1)
  obtain ⟨T', hT', e'⟩ := w890947 (w182019 (algebraMap C.F K) hs'.1)
  rw [e, e']
  exact h T' T C ι κ s s' Φ σ hT.symm hT'.symm hs hs' hσ

end w439130.w893729.Inter
