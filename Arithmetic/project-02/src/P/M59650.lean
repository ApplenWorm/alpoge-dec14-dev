module
public import P.M51548

@[expose] public section

namespace w439130.v262029.w374723.w838338
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v126221

private theorem w862715 {e : ℕ} {σ K : Type} [Field K] [CharZero K] {t : σ → K}
    (h : w536890 e t) : ¬ AlgebraicIndependent ℚ t := by
  obtain ⟨H, hH, -, he⟩ := h
  intro hind
  have w512847 : AlgebraicIndependent ℤ t := hind.restrictScalars (Int.cast_injective (α := ℚ))
  exact hH (w512847 (by rw [he, map_zero]))

private theorem w872292 (X : w289150) (k : X.γ) :
    (fun o : Option (Fin X.m ⊕ Fin X.s) => o.elim (X.c k) X.y) =
      Sum.elim X.T (fun o : Option (Fin X.m) => o.elim (X.c k) (X.c ∘ X.j)) ∘
        fun o => o.elim (Sum.inr none) (Sum.elim (fun i => Sum.inr (some i)) Sum.inl) := by
  funext o
  rcases o with _ | _ | _ <;> rfl

theorem w192693 : w757657 := by
  intro X g hX k
  by_contra w592256
  have hy : AlgebraicIndependent ℚ X.y := hX.indep
  have hcj : AlgebraicIndependent ℚ (X.c ∘ X.j) := hy.comp Sum.inl Sum.inl_injective
  have w046262 : Transcendental (Algebra.adjoin ℚ (Set.range (X.c ∘ X.j))) (X.c k) :=
    Transcendental.of_tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ _) w592256
  have hu := (AlgebraicIndependent.option_iff (x := X.c ∘ X.j) (a := X.c k)).2 ⟨hcj, w046262⟩
  have hmem : ∀ x ∈ Set.range (X.c ∘ X.j) ∪ {X.c k}, x ∈ X.κ := by
    rw [hX.base]
    rintro _ (⟨i, rfl⟩ | h)
    · exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
    · rw [Set.mem_singleton_iff.1 h]; exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  have hrange : Set.range (fun o : Option (Fin X.m) => o.elim (X.c k) (X.c ∘ X.j)) ⊆
      Set.range (algebraMap X.κ X.K) := by
    rintro _ ⟨o, rfl⟩
    refine ⟨⟨_, hmem _ ?_⟩, rfl⟩
    rcases o with _ | i
    · exact Or.inr rfl
    · exact Or.inl ⟨i, rfl⟩
  have w264725 := hu.sumElim_of_tower hrange X.basis.1
  have hH : w854558 g X.y (X.c k) := hX.size.1 k
  apply w862715 hH
  rw [w872292]
  refine w264725.comp _ ?_
  rintro (_ | _ | _) (_ | _ | _) h <;> simp_all

end w439130.v262029.w374723.w838338
