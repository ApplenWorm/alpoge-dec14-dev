import Mathlib

namespace w675311.K.w391934
open IntermediateField Set

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem v929462 {ι κ : Type} [Fintype ι] [Fintype κ] (τ : ι → K) (π : κ → K) (ind : AlgebraicIndependent k τ)
    (alg : ∀ I, IsAlgebraic (adjoin k (range τ)) (π I)) : ∃ (E : IntermediateField k K) (τ' : ι → E) (π' : κ → E) (q : ℕ)
      (y : Fin q → E), algebraMap E K ∘ τ' = τ ∧ algebraMap E K ∘ π' = π ∧ IsTranscendenceBasis k τ' ∧ adjoin k (range y) = ⊤ ∧
        range τ' ⊆ range y ∧ range π' ⊆ range y := by
  let E := adjoin k (range (Sum.elim τ π))
  let w : ι ⊕ κ → E := fun i => ⟨Sum.elim τ π i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have top : adjoin k (range w) = ⊤ := by
    apply lift_injective E
    rw [lift_adjoin, lift_top, ← range_comp]
    rfl
  have e : range (w ∘ (Fintype.equivFin (ι ⊕ κ)).symm) = range w := (Equiv.surjective _).range_comp w
  have w545244 : AlgebraicIndependent k (w ∘ Sum.inl) := AlgebraicIndependent.of_comp E.val ind
  refine ⟨E, w ∘ Sum.inl, w ∘ Sum.inr, _, w ∘ (Fintype.equivFin (ι ⊕ κ)).symm, rfl, rfl, ?_, e ▸ top, e ▸ range_comp_subset_range _ _,
    e ▸ range_comp_subset_range _ _⟩
  rw [w545244.isTranscendenceBasis_iff_isAlgebraic, ← isAlgebraic_adjoin_iff_top]
  have m : (adjoin k (range (w ∘ Sum.inl))).map E.val = adjoin k (range τ) := by
    rw [adjoin_map, ← range_comp]; rfl
  have : adjoin k (range w) ≤ (algebraicClosure (adjoin k (range (w ∘ Sum.inl))) E).restrictScalars k := by
    rw [adjoin_le_iff]
    rintro _ ⟨i | i, rfl⟩
    · exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨w (.inl i), subset_adjoin _ _ ⟨i, rfl⟩⟩ : adjoin k (range (w ∘ Sum.inl))))
    · have := alg i
      rw [← m] at this
      exact mem_algebraicClosure_iff.2 (IsAlgebraic.of_ringHom_of_comp_eq (equivMap (adjoin k (range (w ∘ Sum.inl))) E.val) E.val this
        (equivMap _ E.val).surjective Subtype.val_injective rfl)
  exact ⟨fun a => mem_algebraicClosure_iff.1 (this (top ▸ mem_top))⟩

theorem w766166 (h : (⊤ : IntermediateField k K).FG) (E : IntermediateField k K) : ∃ r : ℕ, Algebra.trdeg E K = r := by
  obtain ⟨S, hS⟩ := h
  have t : adjoin k (S : Set K) ≤ (adjoin E (S : Set K)).restrictScalars k := adjoin_le_iff.2 (subset_adjoin E _)
  have : Algebra.IsAlgebraic (Algebra.adjoin E (S : Set K)) K := isAlgebraic_adjoin_iff_top.1
    ⟨fun a => isAlgebraic_algebraMap (⟨a, t (hS ▸ mem_top)⟩ : adjoin E (S : Set K))⟩
  exact Cardinal.lt_aleph0.1 ((Algebra.IsAlgebraic.trdeg_le_cardinalMk E (S : Set K)).trans_lt S.finite_toSet.lt_aleph0)

theorem w120872 : (⊤ : IntermediateField k k).FG := ⟨∅, Subsingleton.elim _ _⟩

theorem w541933 {E σ : Type} [Field E] [Fintype σ] [DecidableEq σ] (j : E →+* K) (d : σ → σ → E) (h : σ → E) :
    (Matrix.of fun b a => j (d a b) / j (h b)).det = j ((Matrix.of d).det / ∏ c, h c) := by
  have : (Matrix.of fun b a => j (d a b) / j (h b)) = Matrix.of fun b a => (j (h b))⁻¹ * (j.mapMatrix (Matrix.of d)).transpose b a := by
    ext b a; simp [div_eq_inv_mul]
  rw [this, Matrix.det_mul_column, Matrix.det_transpose, ← j.map_det, map_div₀, map_prod, Finset.prod_inv_distrib, div_eq_inv_mul]
end w675311.K.w391934
