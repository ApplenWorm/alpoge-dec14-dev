import Mathlib
set_option autoImplicit false

noncomputable section
open IsLocalRing Matrix

namespace w675311.w682172

theorem v485645 {R : Type} [CommRing R] {Q P : Ideal R} [Q.IsPrime] [P.IsPrime] (h : Q ≤ P) :
    ∃ (O : ValuationSubring Q.ResidueField) (π : R →+* O), (∀ r, π r = 0 ↔ r ∈ Q) ∧ ∀ r, IsUnit (π r) ↔ r ∉ P := by
  have u : ∀ y : P.primeCompl, IsUnit (algebraMap R Q.ResidueField y) := fun y =>
    Ne.isUnit fun z => y.2 (h (Ideal.algebraMap_residueField_eq_zero.1 z))
  obtain ⟨O, m, l⟩ := exists_factor_valuationRing (IsLocalization.lift (S := Localization.AtPrime P) u)
  refine ⟨O, ((IsLocalization.lift (S := Localization.AtPrime P) u).codRestrict O.toSubring m).comp (algebraMap R _), fun r => ?_, fun r => ?_⟩
  · rw [← Ideal.algebraMap_residueField_eq_zero, ← IsLocalization.lift_eq (S := Localization.AtPrime P) u]
    exact Subtype.ext_iff
  · exact (isUnit_map_iff ((IsLocalization.lift (S := Localization.AtPrime P) u).codRestrict O.toSubring m) _).trans
      (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P) P r)

theorem inj {k : Type} [Field k] {m N : ℕ} {w w' : Fin m → Fin N → k} {M : Matrix (Fin m) (Fin m) k} {G : Matrix (Fin N) (Fin N) k}
    (li : LinearIndependent k w') (d : M.det ≠ 0) (e : ∀ i, G *ᵥ w i = ∑ j, M i j • w' j) :
    ∀ t ∈ Submodule.span k (Set.range w), G *ᵥ t = 0 → t = 0 := fun t mt z => by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 mt
  have : c = 0 := eq_zero_of_vecMul_eq_zero d (funext (Fintype.linearIndependent_iff.1 li (c ᵥ* M) (by
    rw [← z, mulVec_sum]
    simp only [mulVec_smul, e, Finset.smul_sum, smul_smul, vecMul, dotProduct, Finset.sum_smul]
    exact Finset.sum_comm)))
  simp [this]

theorem top {k κ ι : Type} [Field k] [Field κ] [Algebra k κ] (x : ι → κ) : ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (j : F →+* κ) (z : ι → F),
    j.comp (algebraMap k F) = algebraMap k κ ∧ (fun i => j (z i)) = x ∧ IntermediateField.adjoin k (Set.range z) = ⊤ := by
  refine ⟨IntermediateField.adjoin k (Set.range x), inferInstance, inferInstance, algebraMap _ κ,
    fun i => ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, rfl, rfl, IntermediateField.lift_injective _ ?_⟩
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem v481252 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {N : ℕ} (f : A →+* B) (j : B →+* C) (g : Matrix (Fin N) (Fin N) A) (z : Fin N → B) :
    (fun i => j ((g.map f *ᵥ z) i)) = g.map (j.comp f) *ᵥ fun i => j (z i) := funext fun i => j.map_mulVec _ _ i

end w675311.w682172
