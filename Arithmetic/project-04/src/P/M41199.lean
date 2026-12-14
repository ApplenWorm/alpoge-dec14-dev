import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

theorem w812889 : w786206 := by
  intro w752587 n X _ U _ C a hp
  have w167635 : ∀ (x : U.Ω) (η : w772194.v506607 n), C.p x = v602423 a η →
      (x : X) ∈ (U.slice a).Ω ∧ (U.slice a).p (x : X) = η := by
    intro x η hx
    have h : U.p (x : X) = v602423 a η := by rw [← hp]; exact hx
    refine ⟨⟨x.2, ?_⟩, ?_⟩
    · rw [h]; simp [v602423]
    · show Fin.tail (U.p (x : X)) = η
      rw [h]; simp [v602423]
  refine ⟨fun f hf O σ hσ => ?_, fun g g' hg => ?_⟩
  · obtain ⟨hO, -, hc, w559541⟩ := hσ
    have he : Continuous (v602423 a) := ((w752587 n a).2.1).continuous
    have hs : (U.slice a).w166675 (v602423 a ⁻¹' O) (fun η => (σ (v602423 a η) : X)) := by
      refine ⟨hO.preimage he, ?_, fun η hη => w167635 _ η (w559541 _ hη)⟩
      exact continuous_subtype_val.comp_continuousOn
        (hc.comp he.continuousOn (fun η hη => hη))
    exact hf _ _ hs
  · unfold w310941.w632355 w166840.v296260
    refine MeasureTheory.lintegral_mono fun η => ?_
    have hmem : ∀ x : C.p ⁻¹' {v602423 a η}, ((x : U.Ω) : X) ∈ (U.slice a).v288850 η := by
      intro x
      obtain ⟨h1, h2⟩ := w167635 (x : U.Ω) η x.2
      exact ⟨h1, h2⟩
    let i : C.p ⁻¹' {v602423 a η} → (U.slice a).v288850 η := fun x => ⟨((x : U.Ω) : X), hmem x⟩
    have hi : Function.Injective i := by
      intro x y hxy
      simp only [i, Subtype.mk.injEq] at hxy
      exact Subtype.ext (Subtype.ext hxy)
    calc ∑' x : C.p ⁻¹' {v602423 a η}, g x
        ≤ ∑' x : C.p ⁻¹' {v602423 a η}, g' (i x : X) := ENNReal.tsum_le_tsum fun x => hg x
      _ ≤ ∑' y : (U.slice a).v288850 η, g' y :=
          ENNReal.tsum_comp_le_tsum_of_injective hi (fun y : (U.slice a).v288850 η => g' y)

end w439130.w705092.v651840
