module
public import P.M53833
public import P.M69908
public import P.M48502

noncomputable section
namespace w439130.w611278.w561494
open Dual
open scoped NNReal ENNReal
open IntermediateField
open w179223 (v765438 w070103 w763949)
open scoped TensorProduct

variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra w687479 F] [Algebra w687479 E] [Algebra w687479 Ω]
  {a : F →ₐ[w687479] Ω} {b : E →ₐ[w687479] Ω}

private theorem w314739 : w919700 a b ↔ v873174 a b ∧ adjoin w687479 (Set.range a ∪ Set.range b) = ⊤ := by
  have e : (algebraMap w687479 F).toAlgebra = ‹Algebra w687479 F› := Algebra.algebra_ext _ _ fun _ => rfl
  rw [w919700, w765773, and_iff_right (a.comp_algebraMap.trans b.comp_algebraMap.symm), e]
  refine and_congr .rfl ?_
  rw [← toSubfield_inj, adjoin_toSubfield, Set.union_eq_self_of_subset_left (s := Set.range (algebraMap w687479 Ω))
    (by rintro _ ⟨c, rfl⟩; exact .inl ⟨_, a.commutes c⟩), Set.union_comm]
  rfl

private theorem w115655 (h : v873174 a b) : ∃ (L : IntermediateField w687479 Ω) (a' : F →ₐ[w687479] L)
    (b' : E →ₐ[w687479] L), w919700 a' b' ∧ L.val.comp a' = a ∧ L.val.comp b' = b := by
  let L := adjoin w687479 (Set.range a ∪ Set.range b)
  refine ⟨L, a.codRestrict L.toSubalgebra fun y => subset_adjoin _ _ (.inl ⟨y, rfl⟩),
    b.codRestrict L.toSubalgebra fun y => subset_adjoin _ _ (.inr ⟨y, rfl⟩), w314739.2 ⟨.v074346 L.val h, ?_⟩, rfl, rfl⟩
  apply lift_injective
  rw [lift_adjoin, lift_top, Set.image_union, ← Set.range_comp, ← Set.range_comp]
  rfl

private theorem w026673 [IsAlgClosed Ω] {g : ℕ} {T : Fin g → F} {t : Fin g → Ω} (hT : v359387 w687479 T)
    (ht : AlgebraicIndependent w687479 t) : ∃ a : F →ₐ[w687479] Ω, a ∘ T = t := by
  let P := MvPolynomial (Fin g) w687479
  let _ : Algebra P F := (MvPolynomial.aeval T : P →ₐ[w687479] F).toRingHom.toAlgebra
  let _ : Algebra P Ω := (MvPolynomial.aeval t : P →ₐ[w687479] Ω).toRingHom.toAlgebra
  have : FaithfulSMul P F := (faithfulSMul_iff_algebraMap_injective _ _).2 hT.1
  have : FaithfulSMul P Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 ht
  have := hT.2
  have : Algebra.IsAlgebraic P F :=
    have := isAlgebraic_adjoin_iff_top.1 (inferInstance : Algebra.IsAlgebraic (adjoin w687479 (Set.range T)) F)
    Algebra.IsAlgebraic.of_ringHom_of_comp_eq (hT.1.aevalEquiv : P →+* Algebra.adjoin w687479 (Set.range T))
      (RingHom.id F) hT.1.aevalEquiv.surjective Function.injective_id (RingHom.ext fun _ => rfl)
  let l : F →ₐ[P] Ω := IsAlgClosed.lift
  have key : ∀ p : P, l (MvPolynomial.aeval T p) = MvPolynomial.aeval t p := l.commutes
  exact ⟨⟨l, fun c => by simpa [P] using key (MvPolynomial.C c)⟩, funext fun i => by simpa [P] using key (.X i)⟩

public theorem w558815 : w524838 := by
  intro _ hD F E _ _ _ _
  refine ⟨fun g T hT => ?_, fun Ω _ _ a b => ⟨fun h => ?_, w314739, fun Φ _ _ i₁ i₂ p h => ?_⟩⟩
  · let R := FractionRing (MvPolynomial (Fin g) E)
    let Ω := AlgebraicClosure R
    have ind := ((MvPolynomial.algebraicIndependent_X (Fin g) E).map' (f := IsScalarTower.toAlgHom E _ R)
      (IsFractionRing.injective _ R)).map' (f := IsScalarTower.toAlgHom E R Ω) (algebraMap R Ω).injective
    obtain ⟨a, w592850⟩ := w026673 hT (ind.restrictScalars (algebraMap w687479 E).injective)
    have := hT.2
    obtain ⟨L, a', b', p, -⟩ := w115655 (a := a) (b := IsScalarTower.toAlgHom w687479 E Ω)
      (v650240.2 fun n x hx y e => Fintype.linearIndependent_iff.1
        (hD w687479 F E Ω a g T inferInstance (w592850 ▸ ind) n x hx) y (by simpa [Algebra.smul_def] using e))
    exact ⟨L, _, _, a', b', p⟩
  · obtain ⟨L, a, b, p, rfl, rfl⟩ := w115655 h
    exact v650240.2 fun n x hx y e => v650240.1
      (w314739.1 (w707955.w952600 _ _ _ _ _ _ _ _ p)).1 n x hx y (L.val.injective (by simpa using e))
  · obtain ⟨L, a, b, p', rfl, rfl⟩ := w115655 h
    have hμ := w070103 i₁ i₂ p
    let _ : Algebra (F ⊗[w687479] E) Φ := (v765438 i₁ i₂).toRingHom.toAlgebra
    have : IsScalarTower w687479 (F ⊗[w687479] E) Φ := .of_algebraMap_eq fun c => ((v765438 i₁ i₂).commutes c).symm
    have : IsDomain (F ⊗[w687479] E) := hμ.isDomain (v765438 i₁ i₂).toRingHom
    have : FaithfulSMul (F ⊗[w687479] E) Φ := (faithfulSMul_iff_algebraMap_injective _ _).2 hμ
    have : IsFractionRing (F ⊗[w687479] E) Φ := .of_field (R := _) (K := Φ) (w763949 i₁ i₂ p)
    have key : ∀ t, IsFractionRing.liftAlgHom (K := Φ) (w070103 a b p') (v765438 i₁ i₂ t) = v765438 a b t :=
      fun t => IsFractionRing.lift_algebraMap (w070103 a b p') t
    exact ⟨L.val.comp (IsFractionRing.liftAlgHom (w070103 a b p')),
      AlgHom.ext fun x => congrArg L.val (by simpa using key (x ⊗ₜ 1)),
      AlgHom.ext fun x => congrArg L.val (by simpa using key (1 ⊗ₜ x))⟩

end w439130.w611278.w561494
