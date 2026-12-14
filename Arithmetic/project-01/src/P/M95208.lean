import P.M32657
import P.M27013
import P.M86264

set_option autoImplicit false
noncomputable section
namespace w803620.w465195
open IntermediateField GT Set

lemma v224228 (hS : w456900) {F F' W W' : Type} [Field F] [CharZero F] [Field F'] [Field W] [Field W'] [Algebra F W] [Algebra F' W']
    (s : F →+* F') (β : W →+* W') (h : ∀ c, β (algebraMap F W c) = algebraMap F' W' (s c)) (hW : w909576 F W)
    (hg : adjoin F' (range β) = ⊤) : w909576 F' W' := by
  let _ := s.toAlgebra
  let _ : Algebra F W' := ((algebraMap F' W').comp s).toAlgebra
  have : IsScalarTower F F' W' := .of_algebraMap_eq fun _ => rfl
  let j : W →ₐ[F] W' := ⟨β, h⟩
  exact hS F F' W' W j hW (w077518 j hg hW.1) (w735673 _ hg)

theorem w670872 (hT : w803620.w357598) (hC : w803620.w720146) (hS : w803620.w456900) (hD : w803620.w825979) : w803620.w994896 := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j _ hfg hG hF W hW
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨-, hl, he⟩ := hT.1 k F L K j hfg hG hF
  have hf : ∀ C : IntermediateField k K, C.FG := fun C => GT.w283778.w642101 le_top hfg
  obtain ⟨C, ι, _, α, hα, h1, h2⟩ := v537254 j hF.1 (fun s => he F L j s hF) hf W
  have h3 : w909576 F (⨆ i, adjoin F (α i '' W) :) := hC F L ι (fun i => adjoin F (α i '' W)) fun i => by
    obtain ⟨s, hs⟩ := hα i
    obtain ⟨β, h4, h5⟩ := w412853 (α i) W
    exact v224228 hS s β (fun c => Subtype.ext ((h4 _).trans (hs c))) hW h5
  rw [h1] at h3
  obtain ⟨j', h4⟩ := w057779 j hl C
  exact ⟨C, hD k F _ C j' (w511741 C (hf C)) h4 h3, h2⟩

end w803620.w465195
