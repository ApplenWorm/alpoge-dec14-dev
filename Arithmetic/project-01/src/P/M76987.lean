import P.M36082

noncomputable section

namespace w439130.w733592.w244784

open IntermediateField

theorem w743071 {F A B : Type} [Field F] [Field A] [Field B] [Algebra F A]
    [Algebra F B] (φ : A →ₐ[F] B) (S : Set A) (z : A) :
    IsAlgebraic (adjoin F (φ '' S)) (φ z) ↔ IsAlgebraic (adjoin F S) z := by
  rw [← adjoin_map]
  exact isAlgebraic_ringHom_iff_of_comp_eq ((adjoin F S).equivMap φ) φ φ.toRingHom.injective
    (by ext; rfl)

theorem w583663 {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    {r : ℕ} (t : Fin r → k) (ht : IsTranscendenceBasis ℚ t) (a : k) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun l => algebraMap k K (t l)))
      (algebraMap k K a) := by
  have := (w743071 (IsScalarTower.toAlgHom ℚ k K) (Set.range t) a).mpr
    (ht.isAlgebraic_field.isAlgebraic a)
  rwa [← Set.range_comp] at this

theorem w200843 {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] {p r : ℕ} (t : Fin r → k) (ht : IsTranscendenceBasis ℚ t) (τ : Fin p → K)
    (f : Fin (p + 1) → K) (hτ : AlgebraicIndependent k τ)
    (hf : ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) (f i))
    (hg : AlgebraicIndependent k fun l : Fin p => f l.succ / f 0) {y : K}
    (hy : y ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f)) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range
      (Sum.elim (fun l : Fin p => f l.succ / f 0) fun l : Fin r => algebraMap k K (t l)))) y := by
  set E := adjoin k (Set.range τ ∪ Set.range f)
  have w355395 : ∀ i, τ i ∈ E := fun i => subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
  have hfE : ∀ i, f i ∈ E := fun i => subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  let w186285 : Fin p → E := fun i => ⟨τ i, w355395 i⟩
  let w269027 : Fin p → E := fun l => ⟨f l.succ / f 0, E.div_mem (hfE _) (hfE _)⟩
  have hle : E ≤ (algebraicClosure (adjoin k (Set.range τ)) K).restrictScalars k := by
    refine adjoin_le_iff.mpr ?_
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact mem_algebraicClosure_iff.mpr
        (isAlgebraic_algebraMap (⟨τ i, subset_adjoin _ _ ⟨i, rfl⟩⟩ : adjoin k (Set.range τ)))
    · exact mem_algebraicClosure_iff.mpr (hf i)
  have w951511 : IsTranscendenceBasis k w186285 := by
    refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
      ⟨AlgebraicIndependent.of_comp E.val hτ, isAlgebraic_adjoin_iff_top.mp ⟨fun z => ?_⟩⟩
    refine (w743071 E.val _ z).mp ?_
    rw [← Set.range_comp]
    exact mem_algebraicClosure_iff.mp (hle z.2)
  have hgi : AlgebraicIndependent k w269027 := AlgebraicIndependent.of_comp E.val hg
  have hc : Algebra.trdeg k E ≤ Cardinal.mk (Fin p) := w951511.cardinalMk_eq_trdeg.symm.le
  have w060250 : IsTranscendenceBasis k w269027 := hgi.isTranscendenceBasis_of_trdeg_le_of_finite hc
  have hT := (ht.sumElim_comp w060250).isAlgebraic_field
  have :=
    (w743071 (IsScalarTower.toAlgHom ℚ E K) _ ⟨y, hy⟩).mpr (hT.isAlgebraic _)
  have w990265 : (IsScalarTower.toAlgHom ℚ E K) ∘ Sum.elim w269027 (algebraMap k E ∘ t) =
      Sum.elim (fun l : Fin p => f l.succ / f 0) fun l : Fin r => algebraMap k K (t l) := by
    ext (l | l) <;> rfl
  rwa [← Set.range_comp, w990265] at this

end w439130.w733592.w244784
