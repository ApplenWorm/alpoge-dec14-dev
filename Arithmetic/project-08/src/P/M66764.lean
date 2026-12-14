module

public import P.M58483
public import P.M19892

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Module Polynomial

variable {F : Type} [Field F]

private theorem w037097.v950772 {K : IntermediateField F (AlgebraicClosure F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ} (w573381 : IsNonarchimedean v)
    {σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F} (hσ : w037097 K v σ)
    {x : AlgebraicClosure F} (hx : v x ≤ 1) : v (σ x) ≤ 1 := by
  have h : σ x = (σ x - x) + x := by ring
  rw [h]
  exact (w573381 _ _).trans (max_le (hσ.2 x hx).le hx)

private theorem w037097.mul {K : IntermediateField F (AlgebraicClosure F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ} (w573381 : IsNonarchimedean v)
    {σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F} (hσ : w037097 K v σ)
    (hτ : w037097 K v τ) : w037097 K v (σ * τ) := by
  refine ⟨K.fixingSubgroup.mul_mem hσ.1 hτ.1, fun x hx => ?_⟩
  have h : (σ * τ) x - x = (σ (τ x) - τ x) + (τ x - x) := by
    rw [AlgEquiv.mul_apply]; ring
  rw [h]
  exact lt_of_le_of_lt (w573381 _ _) (max_lt (hσ.2 _ (hτ.v950772 w573381 hx)) (hτ.2 x hx))

private theorem w800511 (K : IntermediateField F (AlgebraicClosure F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ) (x : AlgebraicClosure F) :
    {y | ∃ σ, w037097 K v σ ∧ σ x = y}.Finite := by
  refine ((minpoly F x).rootSet (AlgebraicClosure F)).toFinite.subset ?_
  rintro _ ⟨σ, -, rfl⟩
  rw [mem_rootSet]
  refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x), ?_⟩
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]

private theorem w463643 {K : IntermediateField F (AlgebraicClosure F)}
    {v : AbsoluteValue (AlgebraicClosure F) ℝ} (w573381 : IsNonarchimedean v)
    (x : AlgebraicClosure F) (s : Finset (AlgebraicClosure F))
    (hs : ∀ y, y ∈ s ↔ ∃ σ, w037097 K v σ ∧ σ x = y)
    {σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F} (hσ : w037097 K v σ) :
    σ (∏ y ∈ s, y) = ∏ y ∈ s, y := by
  classical
  have hsub : s.image σ ⊆ s := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨τ, hτ, rfl⟩ := (hs y).1 hy
    exact (hs _).2 ⟨σ * τ, hσ.mul w573381 hτ, rfl⟩
  have himage : s.image σ = s :=
    Finset.eq_of_subset_of_card_le hsub (Finset.card_image_of_injective s σ.injective).ge
  rw [map_prod]
  conv_rhs => rw [← himage]
  rw [Finset.prod_image fun a _ b _ h => σ.injective h]

private theorem w941855 [NumberField F]
    (K : IntermediateField F (AlgebraicClosure F)) (w : HeightOneSpectrum (𝓞 F))
    (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (D : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (hK : FiniteDimensional F K)
    (w573381 : w163464 w v D) (x : AlgebraicClosure F) :
    ∃ (s : Finset (AlgebraicClosure F)) (c : F) (e : ℕ),
      (∀ y, y ∈ s ↔ ∃ σ, w037097 K v σ ∧ σ x = y) ∧ 1 ≤ e ∧ e ≤ finrank F K ∧
        v (∏ y ∈ s, y) ^ e = v (algebraMap F _ c) := by
  classical
  have hna : IsNonarchimedean v := w573381.1
  set s := (w800511 K v x).toFinset with w333378
  have hs : ∀ y, y ∈ s ↔ ∃ σ, w037097 K v σ ∧ σ x = y := fun y => by
    rw [w333378, Set.Finite.mem_toFinset]; rfl
  set M : IntermediateField F (AlgebraicClosure F) := K ⊔ IntermediateField.adjoin F {x}
  have w314189 : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional F (IntermediateField.adjoin F {x}) :=
    IntermediateField.adjoin.finiteDimensional w314189
  have : FiniteDimensional F M := IntermediateField.finiteDimensional_sup _ _
  set N : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.normalClosure F M (AlgebraicClosure F)
  have w183210 : FiniteDimensional F N := normalClosure.is_finiteDimensional F M _
  have w588210 : Normal F N := normalClosure.normal F M _
  have hMN : M ≤ N := IntermediateField.le_normalClosure M
  have hKN : K ≤ N := le_sup_left.trans hMN
  have w254376 : x ∈ N := hMN (le_sup_right (a := K) (IntermediateField.mem_adjoin_simple_self F x))
  have w362117 : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ z ∈ N, σ z ∈ N := by
    intro σ z hz
    exact (IntermediateField.normal_iff_forall_map_le.1 w588210 (σ : _ →ₐ[F] _))
      ((IntermediateField.mem_map N).2 ⟨z, hz, rfl⟩)
  have w328037 : (∏ y ∈ s, y) ∈ N := by
    refine N.prod_mem fun y hy => ?_
    obtain ⟨σ, -, rfl⟩ := (hs y).1 hy
    exact w362117 σ x w254376
  obtain ⟨k, w966832, hk⟩ :=
      w395800 K N w v D w183210 w588210 hKN w573381 _ w328037 fun τ w855932 hτ => by
    obtain ⟨σ, hσ, hστ⟩ := w783581 K N w v D w588210 hKN w573381 τ w855932 hτ
    rw [← hστ _ w328037]
    exact w463643 hna x s hs hσ
  obtain ⟨s', c, hs', hc⟩ := w573381.2.2.2.2 k
  have w483853 : ∀ y ∈ s', v y = v k := fun y hy => by
    obtain ⟨σ, hσ, rfl⟩ := (hs' y).1 hy
    exact w573381.2.2.2.1 σ hσ k
  have w728137 : v (∏ y ∈ s', y) = v k ^ s'.card := by
    rw [map_prod, Finset.prod_congr rfl w483853, Finset.prod_const]
  have w344537 : k ∈ s' := (hs' k).2 ⟨1, w573381.2.1, rfl⟩
  have hroots : s' ⊆ ((minpoly F k).aroots (AlgebraicClosure F)).toFinset := by
    intro y hy
    obtain ⟨σ, -, rfl⟩ := (hs' y).1 hy
    rw [Multiset.mem_toFinset, mem_aroots]
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral k), ?_⟩
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  have hcard : s'.card ≤ finrank F K := by
    calc s'.card ≤ ((minpoly F k).aroots (AlgebraicClosure F)).toFinset.card :=
          Finset.card_le_card hroots
      _ ≤ Multiset.card ((minpoly F k).aroots (AlgebraicClosure F)) := Multiset.toFinset_card_le _
      _ ≤ ((minpoly F k).map (algebraMap F (AlgebraicClosure F))).natDegree := card_roots' _
      _ = (minpoly F k).natDegree := natDegree_map _
      _ = (minpoly F (⟨k, w966832⟩ : K)).natDegree := by rw [IntermediateField.minpoly_eq]
      _ ≤ finrank F K := minpoly.natDegree_le _
  refine ⟨s, c, s'.card, hs, Finset.card_pos.2 ⟨k, w344537⟩, hcard, ?_⟩
  rw [hk, ← w728137, hc]

theorem w588630 : w517342 := by
  intro F _ _ K w v D hK w573381 x
  exact w941855 K w v D hK w573381 x

end w387988
