module
public import P.M40813

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory

def w053553 (L : Type) [Field L] : w864268 L where
  toOver := 𝟙_ _
  grp := inferInstance
  proper := inferInstanceAs (IsProper (𝟙 (Spec (.of L))))
  integral := ⟨fun K _ y Z fst snd h =>
    have : IsIso snd := h.isIso_snd_of_isIso (inferInstanceAs (IsIso (𝟙 (Spec (.of L)))))
    IsIntegral.of_isIso (inv snd)⟩

def w354542 (L R : Type) [Field L] [CommRing R] [Algebra R L] : w611878 (w053553 L) R where
  left := Spec (.of R)
  hom := 𝟙 _
  smooth := inferInstance
  separated := inferInstance
  w004176 := inferInstance
  w630204 := Spec.map (CommRingCat.ofHom (algebraMap R L))
  isPullback := IsPullback.id_vert _

theorem w688782 : v287062 := fun L R _ _ _ => by
  refine ⟨_, w354542 L R, fun Y Y' y y' j _ h φ hφ => ⟨y, ⟨Category.comp_id _, ?_⟩, fun f hf => ?_⟩,
    inferInstanceAs (IsProper (𝟙 (Spec (.of R))))⟩
  · obtain rfl : φ = y' := (Category.comp_id _).symm.trans hφ
    exact h.w
  · exact (Category.comp_id _).symm.trans hf.1

end w439130.w611278.w681870
