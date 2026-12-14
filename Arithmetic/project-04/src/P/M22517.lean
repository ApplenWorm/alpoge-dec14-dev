import P.M00897
import P.M40362

set_option autoImplicit false
noncomputable section
namespace w258468.w069090.V
open w848704 (w687479)
open w803620
theorem w162415 (w676138 : w803620.w846000) (rel : w803620.w243048) : w258468.V.w290664 := by
  intro wp F _ _ Q w461042 hQ Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D w442252 tb w357546 w281695 gt
  obtain ⟨σ, _, s, hs⟩ := w803620.w897264.w163539 w461042
  letI := Fintype.ofFinite σ
  letI := Classical.decEq σ
  letI : Algebra w687479 Ω := ((algebraMap F Ω).comp (algebraMap w687479 F)).toAlgebra
  letI : Algebra w687479 R := ((algebraMap F R).comp (algebraMap w687479 F)).toAlgebra
  haveI : IsScalarTower w687479 F Ω := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower w687479 Ω R := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω R _
  obtain ⟨m, m0, l, r, ψ, bi, h1, h2⟩ := wp Ω R (σ ⊕ τ) κ (Sum.elim (algebraMap F Ω ∘ s) t) y D (v021549.trans w461042 w442252) (w398686 hs tb) w357546 w281695 gt
  have w430135 : Fintype.card σ ≤ Q := by
    rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_fintype] at hQ
    exact_mod_cast hQ
  refine ⟨m, m0, l, r, ψ, bi, h1, fun Λ _ _ => (h2 Λ).imp fun a h => ⟨h.1, fun L _ _ _ _ ι w857491 D' f' O o => ?_⟩⟩
  letI : Algebra w687479 L := ((algebraMap F L).comp (algebraMap w687479 F)).toAlgebra
  haveI : IsScalarTower w687479 F L := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower w687479 Ω L := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω L _
  have g := h.2 L ι w857491
  have w317680 : IsTranscendenceBasis w687479 (Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι) := by
    have := (w398686 hs f'.tb).comp_equiv (Equiv.sumAssoc σ τ ((Λ × Fin r) × κ))
    convert this using 1
    ext ((i | i) | i)
    · exact (IsScalarTower.algebraMap_apply F Ω L _).symm
    · rfl
    · rfl
  obtain ⟨⟨D₁, f₁, -⟩, -⟩ := w676138 w687479 L (v021549.trans w461042 f'.fg) _ _ w317680
  let e : τ ⊕ (Λ × Fin r) × κ ↪ (σ ⊕ τ) ⊕ (Λ × Fin r) × κ := Function.Embedding.inr.sumMap (Function.Embedding.refl _)
  have w337609 : Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι ∘ e = Z t y ι := by ext (i | i) <;> rfl
  refine ((rel w687479 F L _ _ _ D₁ D' e f₁ (by rw [w337609]; exact f') ?_).2 O o _ _ _).1 ((g D₁ f₁ O o.v105279).mono ((pow_le_pow_left' (w161048 (w017923 _ _) fun i => ?_) _).trans
    (pow_le_pow_right' (w017923 _ _) (Nat.mul_le_mul_right _ (by rw [Fintype.card_sum]; omega)))))
  swap
  · show O.valuation (algebraMap Ω L (Sum.elim (algebraMap F Ω ∘ s) t ((Fintype.equivFin _).symm i))) ≤ _
    rcases (Fintype.equivFin (σ ⊕ τ)).symm i with j | j
    · exact ((O.valuation_le_one_iff _).2 (IsScalarTower.algebraMap_apply F Ω L (s j) ▸ o.2 _)).trans (w017923 _ _)
    · simpa using w647261 (algebraMap Ω L ∘ w258468.V.v688623 t) O (Fintype.equivFin τ j)
  rintro ((i | i) | i) hi
  · exact ⟨s i, IsScalarTower.algebraMap_apply F Ω L _⟩
  · exact (hi ⟨.inl i, rfl⟩).elim
  · exact (hi ⟨.inr i, rfl⟩).elim
end w258468.w069090.V
