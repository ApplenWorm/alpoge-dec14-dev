import P.M19154
import P.M40362

set_option autoImplicit false
noncomputable section
namespace w803620.w190629
open w848704 (w687479)
theorem w569651 (w676138 : w803620.w846000) (rel : w803620.w243048) : w803620.w937896 := by
  intro wp F _ _ w461042 Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D w442252 tb w357546 w281695 gt
  obtain ⟨σ, _, s, hs⟩ := w803620.w897264.w163539 w461042
  letI := Fintype.ofFinite σ
  letI := Classical.decEq σ
  letI : Algebra w687479 Ω := ((algebraMap F Ω).comp (algebraMap w687479 F)).toAlgebra
  letI : Algebra w687479 R := ((algebraMap F R).comp (algebraMap w687479 F)).toAlgebra
  haveI : IsScalarTower w687479 F Ω := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower w687479 Ω R := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω R _
  obtain ⟨m, m0, c, l, r, b, ψ, h1, h2⟩ := wp Ω R (σ ⊕ τ) κ (Sum.elim (algebraMap F Ω ∘ s) t) y D (v021549.trans w461042 w442252) (w398686 hs tb) w357546 w281695 gt
  refine ⟨m, m0, c, l, r, b, ψ, h1, fun n L _ _ _ _ ι w857491 => ?_⟩
  letI : Algebra w687479 L := ((algebraMap F L).comp (algebraMap w687479 F)).toAlgebra
  haveI : IsScalarTower w687479 F L := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower w687479 Ω L := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω L _
  obtain ⟨a, g, ne⟩ := h2 n L ι w857491
  refine ⟨a, fun D' f' O o => ?_, ne⟩
  have w317680 : IsTranscendenceBasis w687479 (Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι) := by
    have := (w398686 hs f'.tb).comp_equiv (Equiv.sumAssoc σ τ (Fin n × κ))
    convert this using 1
    ext ((i | i) | i)
    · exact (IsScalarTower.algebraMap_apply F Ω L _).symm
    · rfl
    · rfl
  obtain ⟨⟨D₁, f₁, -⟩, -⟩ := w676138 w687479 L (v021549.trans w461042 f'.fg) _ _ w317680
  let e : τ ⊕ Fin n × κ ↪ (σ ⊕ τ) ⊕ Fin n × κ := Function.Embedding.inr.sumMap (Function.Embedding.refl _)
  have w337609 : Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι ∘ e = Z t y ι := by ext (i | i) <;> rfl
  refine ((rel w687479 F L _ _ _ D₁ D' e f₁ (by rw [w337609]; exact f') ?_).2 O o _ _ _).1 (g D₁ f₁ O o.v105279)
  rintro ((i | i) | i) hi
  · exact ⟨s i, IsScalarTower.algebraMap_apply F Ω L _⟩
  · exact (hi ⟨.inl i, rfl⟩).elim
  · exact (hi ⟨.inr i, rfl⟩).elim
end w803620.w190629
