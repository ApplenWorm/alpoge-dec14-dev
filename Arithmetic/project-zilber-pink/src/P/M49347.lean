module
public import P.M85910
public import P.M27444
public import P.M51051
public import P.M17221

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w883580.Field.w234940
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem w780221 (S T : h.W.M.Sub Unit) :
    w322504.w553964 ((h.e Unit S).w668941 (h.e Unit T)) =
      Fintype.card h.D * ∑ᶠ σ : L ≃ₐ[ℚ] L, w322504.w553964 (S ⊓ h.w670872 σ Unit T) := by
  classical
  have w428092 : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
      (A : h.A.M.Sub ι), (A.map t).map s = A.map (s * t) := by
    intro ι κ μ _ _ _ s t A
    apply Subtype.ext
    simp only [v747052.Sub.map, w108821, Submodule.map_comp]
  have w313712 : ∀ {ι : Type} [Fintype ι] {_ : DecidableEq ι} (A : h.A.M.Sub ι),
      A.map (1 : Matrix ι ι ℚ) = A := by
    intro ι _ _ A
    apply Subtype.ext
    simp [v747052.Sub.map]
  have hmono : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) {A B : h.A.M.Sub ι}, A ≤ B →
      A.map t ≤ B.map t := fun _ _ _ hAB => Submodule.map_mono hAB
  have heq : ((h.e Unit S).w668941 (h.e Unit T)).map (w190027.v384309 h.b) =
      v747052.Sub.v361912 fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.w670872 σ Unit T) := by
    refine le_antisymm (w190027.w385796 h S T) ?_
    calc (v747052.Sub.v361912 fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.w670872 σ Unit T))
        = ((v747052.Sub.v361912 fun σ : L ≃ₐ[ℚ] L => h.e Unit (S ⊓ h.w670872 σ Unit T)).map
            (w190027.w079352 h.b)).map (w190027.v384309 h.b) := by
          rw [w428092, w190027.w889335, w313712]
      _ ≤ _ := hmono _ (w190027.w473148 h S T)
  rw [← w898840.w675142 (w190027.w487623 h.b) ((h.e Unit S).w668941 (h.e Unit T)), heq,
    w322504.w476142, finsum_eq_sum_of_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => h.w878645 _

end w883580.Field.w234940
