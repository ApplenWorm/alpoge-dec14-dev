module
public import P.M52733

@[expose] public section

noncomputable section
namespace w439130.w843312
open IntermediateField

namespace w498825
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem w283196 (t : K) [FiniteDimensional F⟮t⟯ K] :
    (⊤ : IntermediateField F K).FG := by
  have : Algebra.EssFiniteType F F⟮t⟯ :=
    IntermediateField.essFiniteType_iff.mpr (fg_adjoin_of_finite (Set.finite_singleton t))
  have : Algebra.EssFiniteType F K := Algebra.EssFiniteType.comp F F⟮t⟯ K
  exact fg_top F K

theorem w570363 (t : K) (ht : Transcendental F t) [FiniteDimensional F⟮t⟯ K] :
    Algebra.trdeg F K = 1 := by
  have hb : IsTranscendenceBasis F ![t] := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨algebraicIndependent_iff_transcendental.mpr ht, ?_⟩
    have hr : Set.range ![t] = {t} := by simp
    rw [hr, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  simpa using hb.cardinalMk_eq_trdeg.symm

end w498825

open w498825 in
theorem w078113 : w498825 := by
  intro F K _ _ _ h
  obtain ⟨⟨t, ht, hfin⟩, hclosed⟩ := h
  exact ⟨w283196 t, w570363 t ht, fun x hx => hclosed x hx⟩

end w439130.w843312
