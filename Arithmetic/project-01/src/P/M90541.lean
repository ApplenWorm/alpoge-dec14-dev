import Mathlib
set_option autoImplicit false

noncomputable section
namespace w675311.B.w182288
open Set IntermediateField

theorem w884758 {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {τ : ι → Ω} (h : AlgebraicIndependent k τ) :
    ∃ (E : IntermediateField k Ω) (τ' : ι → E), IsAlgClosed E ∧ (∀ z, z ∈ E ↔ IsAlgebraic (adjoin k (range τ)) z) ∧
      IsTranscendenceBasis k τ' ∧ algebraMap E Ω ∘ τ' = τ := by
  obtain ⟨E, a, b⟩ : ∃ E : IntermediateField k Ω, IsAlgClosed E ∧ ∀ z, z ∈ E ↔ IsAlgebraic (adjoin k (range τ)) z :=
    ⟨(algebraicClosure (adjoin k (range τ)) Ω).restrictScalars k,
      (IsAlgClosure.isAlgClosed (adjoin k (range τ)) : IsAlgClosed (algebraicClosure (adjoin k (range τ)) Ω)),
      fun _ => mem_algebraicClosure_iff⟩
  obtain ⟨τ, rfl⟩ : ∃ τ' : ι → E, E.val ∘ τ' = τ :=
    ⟨fun i => ⟨τ i, (b _).2 (isAlgebraic_algebraMap (⟨τ i, subset_adjoin _ _ ⟨i, rfl⟩⟩ : adjoin k (range τ)))⟩, rfl⟩
  refine ⟨E, τ, a, b, (AlgebraicIndependent.of_comp E.val h).isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun z => ?_⟩, rfl⟩
  have := isAlgebraic_adjoin_iff.1 ((b z).1 z.2)
  rw [range_comp, ← AlgHom.map_adjoin] at this
  exact IsAlgebraic.of_ringHom_of_comp_eq (E.val.subalgebraMap (Algebra.adjoin k (range τ))).toRingHom E.val.toRingHom this
    (E.val.subalgebraMap_surjective _) Subtype.val_injective rfl

theorem w909611 {E ι : Type} [Field E] (i i' : Algebra ℚ E) {τ : ι → E} (h : letI := i; IsTranscendenceBasis ℚ τ) :
    letI := i'; IsTranscendenceBasis ℚ τ := by
  obtain rfl : i = i' := Subsingleton.elim _ _
  exact h

theorem w902116 {K Ω R R' ι : Type} [Field K] [Field Ω] [Field R] [Field R'] [Algebra K R] [Algebra Ω R'] {φ : K →+* Ω} {j : R →+* R'}
    (h : ∀ c, j (algebraMap K R c) = algebraMap Ω R' (φ c)) (t : adjoin Ω (range j) = ⊤) {y : ι → R} (t' : adjoin K (range y) = ⊤) :
    adjoin Ω (range (j ∘ y)) = ⊤ :=
  top_unique (t.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun z => (Subfield.closure_le
    (t := (adjoin Ω (range (j ∘ y))).toSubfield.comap j)).2 (union_subset (range_subset_iff.2 fun c =>
      show j _ ∈ adjoin Ω (range (j ∘ y)) from (h c).symm ▸ IntermediateField.algebraMap_mem _ _) (range_subset_iff.2 fun i => subset_adjoin Ω _ ⟨i, rfl⟩))
        (t'.ge (mem_top (x := z))))))

theorem w348245 {k K : Type} [Field k] [Field K] [Algebra k K] {T : Set K} (t : adjoin k T = ⊤) {A : Subalgebra k K} (h : T ⊆ A) :
    IsFractionRing A K := .of_field _ _ fun y => by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_adjoin_iff_div.1 (t.ge (mem_top (x := y)))
  exact ⟨⟨a, Algebra.adjoin_le h ha⟩, ⟨b, Algebra.adjoin_le h hb⟩, rfl⟩

theorem w421220 (E L : Type) [Field E] [IsAlgClosed E] [Field L] [Algebra E L] [Module.Finite E L] : Nonempty (L →ₐ[E] E) := ⟨IsAlgClosed.lift⟩
theorem w023841 (E A : Type) [Field E] [IsAlgClosed E] [CommRing A] [Nontrivial A] [Algebra E A] [Algebra.FiniteType E A] :
    Nonempty (A →ₐ[E] E) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let _ := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing E (A ⧸ m)
  exact (w421220 E (A ⧸ m)).map fun r => r.comp (Ideal.Quotient.mkₐ E m)
theorem ring (E : Type) {Ω : Type} [Field E] [IsAlgClosed E] [Field Ω] [Algebra E Ω] {T : Set Ω} (h : T.Finite) :
    ∃ B : Subalgebra E Ω, B.FG ∧ T ⊆ B ∧ Nonempty (B →ₐ[E] E) := by
  have f : (Algebra.adjoin E T).FG := Subalgebra.fg_def.2 ⟨T, h, rfl⟩
  have := (Subalgebra.fg_iff_finiteType _).1 f
  exact ⟨_, f, Algebra.subset_adjoin, w023841 E _⟩

open MvPolynomial
theorem w162210 {J σ K : Type} [Finite J] [CommRing K] (G : J → MvPolynomial σ K) : ∃ T : Set K, T.Finite ∧ (∀ j α, (G j).coeff α ∈ T) ∧
    ∀ S : Set K, (∀ j α, (G j).coeff α ∈ S) → T ⊆ S := by
  refine ⟨⋃ j, range (G j).coeff, finite_iUnion fun j => (((G j).support.finite_toSet.image (G j).coeff).insert 0).subset ?_,
    fun j α => mem_iUnion.2 ⟨j, α, rfl⟩, fun S h => iUnion_subset fun j => range_subset_iff.2 (h j)⟩
  rintro _ ⟨α, rfl⟩
  exact (eq_or_ne _ 0).imp_right fun n => ⟨α, mem_support_iff.2 n, rfl⟩
theorem v105279 {σ A B : Type} [CommRing A] [CommRing B] (j : A →+* B) (P : MvPolynomial σ B) (h : ∀ α, ∃ a, j a = P.coeff α) :
    ∃ P', map j P' = P := by
  rw [P.as_sum]
  exact (map j).range.sum_mem fun α _ => (h α).elim fun a e => ⟨monomial α a, (map_monomial _ _ _).trans (congrArg _ e)⟩
end w675311.B.w182288
