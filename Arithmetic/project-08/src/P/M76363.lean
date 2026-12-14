import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

theorem w875520 : w289201 := open CategoryTheory AlgebraicGeometry in by
  intro w388331 w247499 w759689 w269173 w682920 w645112 w729143 w282145 w927910 w094850 w572563 F _ _ C w O hO
  have : IsDiscreteValuationRing O := (w388331 F C.field w O ∅ C.w236986 hO).1.1
  have hgen : w782387 F C.field C.w236986 := (w572563 F C).2.2.1
  constructor
  · rintro ⟨𝒳, t, i, hs, hp, hpb⟩
    obtain ⟨-, hint, e, he⟩ := w269173 F C O 𝒳 t i hs hpb
    have := hint
    have := hp
    have : SmoothOfRelativeDimension 1 t := w682920 F C O 𝒳 t i hs hpb
    obtain ⟨𝒜, h𝒜⟩ := w759689 O C.field 𝒳 t e (fun a => by rw [he a]; rfl)
    exact (w388331 F C.field w O 𝒜 C.w236986 hO).2 h𝒜 hgen
  · intro hw
    obtain ⟨φ, hφ, w387345⟩ := w247499 F C.field w O C.w236986 hO hgen hw
    have w018247 : φ ≠ 0 := fun h => hφ (h ▸ isAlgebraic_zero)
    obtain ⟨G⟩ := w729143 O C.field φ w018247
    obtain ⟨w031074, hsmooth⟩ := w282145 O C.field φ G w018247
    obtain ⟨G', i', w991977⟩ := w927910 F C.field O φ G w018247
    obtain ⟨C', e, he, ⟨f⟩, -⟩ := w094850 F C.field φ G' (w572563 F C).1 hφ
    obtain ⟨e2, w441559⟩ := (w645112 F C C').2 ⟨f.symm⟩
    refine ⟨G.X, G.t, CategoryStruct.comp e2.hom (CategoryStruct.comp e.hom i'),
      hsmooth (fun ψ hψ => (w387345 ψ hψ).1), w031074 (fun ψ hψ => (w387345 ψ hψ).2), ?_⟩
    have sq : IsPullback (CategoryStruct.comp e2.hom e.hom) C.hom G'.t (CategoryStruct.id _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Category.assoc, he, w441559]⟩
    simpa using sq.paste_horiz w991977

end w439130.w285463
