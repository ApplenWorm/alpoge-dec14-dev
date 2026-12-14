import P.M99403

set_option autoImplicit false
noncomputable section
namespace w258468.w743976
open MvPolynomial IntermediateField Set Cardinal
open w341306.w618655 (w851393)
theorem v602423 (L : Type) [Field L] [CharZero L] [Countable L] : Nonempty (L →+* ℂ) := by
  have e : #(AlgebraicClosure (FractionRing (MvPolynomial ℂ L))) = #ℂ := by
    have c : ℵ₀ ≤ #ℂ := aleph0_le_mk ℂ
    refine le_antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max (FractionRing (MvPolynomial ℂ L)) _).trans (max_le ?_ c)) ?_
    · rw [IsFractionRing.cardinalMk (MvPolynomial ℂ L)]
      exact MvPolynomial.cardinalMk_le_max.trans (max_le (max_le (mk_le_aleph0.trans c) le_rfl) c)
    · exact mk_le_of_injective (((algebraMap (FractionRing (MvPolynomial ℂ L)) _).injective.comp (IsFractionRing.injective (MvPolynomial ℂ L) _)).comp X_injective)
  let f : L →+* AlgebraicClosure (FractionRing (MvPolynomial ℂ L)) := ((algebraMap (FractionRing (MvPolynomial ℂ L)) _).comp (algebraMap (MvPolynomial ℂ L) _)).comp C
  have : CharZero (AlgebraicClosure (FractionRing (MvPolynomial ℂ L))) := (f.charZero_iff f.injective).1 inferInstance
  obtain ⟨g⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := ℂ) (aleph0_lt_continuum.trans_eq mk_complex.symm) (Cardinal.eq.1 e.symm)
  exact ⟨g.symm.toRingHom.comp f⟩
theorem w455873 {F K : Type} [Field F] [Field K] [Algebra F K] [Countable F] {S : Set K} (h : S.Countable) : Countable (adjoin F S) :=
  mk_le_aleph0_iff.1 ((cardinalMk_adjoin_le F S).trans (sup_le (sup_le mk_le_aleph0 h.le_aleph0) le_rfl))
theorem w804376 (F K : Type) [Field F] [Field K] [Algebra F K] [Countable F] [Algebra.IsAlgebraic F K] : Countable K :=
  mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max F K).trans (max_le mk_le_aleph0 le_rfl))
theorem small {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {S : Set k} (h : S.Countable) :
    ∃ (k₀ : Type) (_ : Field k₀) (_ : Algebra k₀ k), IsAlgClosed k₀ ∧ CharZero k₀ ∧ Countable k₀ ∧ S ⊆ range (algebraMap k₀ k) := by
  have := w455873 (F := ℚ) h
  refine ⟨algebraicClosure (adjoin ℚ S) k, inferInstance, inferInstance, IsAlgClosure.isAlgClosed (adjoin ℚ S), (algebraMap _ k).charZero,
    w804376 (adjoin ℚ S) _, fun a m => ?_⟩
  exact ⟨⟨a, (algebraicClosure (adjoin ℚ S) k).algebraMap_mem ⟨a, subset_adjoin ℚ S m⟩⟩, rfl⟩
theorem tow (F k K : Type) [Field F] [Field k] [Field K] [Algebra F k] [Algebra k K] : ∃ _ : Algebra F K, IsScalarTower F k K :=
  let _ : Algebra F K := ((algebraMap k K).comp (algebraMap F k)).toAlgebra
  ⟨_, IsScalarTower.of_algebraMap_eq fun _ => rfl⟩
theorem v036057 {Ω F k τ : Type} [Field Ω] [Field F] [Field k] (ρ : Ω →+* k) (α : F →+* k) (e : τ → Ω) (h : ∀ n, ρ (e n) ∈ range α) :
    ∃ (Ω₀ : Type) (_ : Field Ω₀) (_ : Ω₀ →+* Ω) (ρ₀ : Ω₀ →+* F) (e₀ : τ → Ω₀), ρ ∘ e = α ∘ ρ₀ ∘ e₀ :=
  ⟨α.fieldRange.comap ρ, inferInstance, Subfield.subtype _,
    α.rangeRestrictFieldEquiv.symm.toRingHom.comp (ρ.restrict (α.fieldRange.comap ρ) α.fieldRange fun _ m => m), fun n => ⟨e n, h n⟩,
    funext fun n => (congrArg Subtype.val (α.rangeRestrictFieldEquiv.apply_symm_apply ⟨ρ (e n), h n⟩)).symm⟩
variable {F K L M τ ι : Type} [Field F] [Field K] [Field L] [Field M] [Algebra F K] [Algebra F L] [Algebra F M]
variable (F) in
theorem gen [Countable F] [Countable τ] (w : τ → K) : ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra F K₀) (i : K₀ →ₐ[F] K) (w₀ : τ → K₀), w = i ∘ w₀ ∧ adjoin F (range w₀) = ⊤ ∧ Countable K₀ := by
  refine ⟨adjoin F (range w), inferInstance, inferInstance, val _, fun t => ⟨w t, subset_adjoin F _ (mem_range_self t)⟩, rfl, ?_, w455873 (countable_range w)⟩
  apply IntermediateField.map_injective (adjoin F (range w)).val
  rw [adjoin_map, ← range_comp, ← AlgHom.fieldRange_eq_map, fieldRange_val]
  rfl
theorem v236714 (g : K →ₐ[F] M) (i : L →ₐ[F] M) {w : τ → K} (top : adjoin F (range w) = ⊤) (h : ∀ t, g (w t) ∈ i.fieldRange) : ∃ j : K →ₐ[F] L, ∀ a, i (j a) = g a := by
  have l : adjoin F (range w) ≤ i.fieldRange.comap g := adjoin_le_iff.2 (range_subset_iff.2 h)
  have m : ∀ a, g a ∈ i.range := fun a => l (top ▸ mem_top)
  exact ⟨(AlgEquiv.ofInjectiveField i).symm.toAlgHom.comp (g.codRestrict _ m), fun a => congrArg Subtype.val ((AlgEquiv.ofInjectiveField i).apply_symm_apply ⟨g a, m a⟩)⟩
theorem w492447 [Fintype ι] {b : ℕ} {y : ι → K} {u : K} (h : w851393 b y u) (W : IntermediateField F K) (m : ∀ i, y i ∈ W) : IsAlgebraic W u := by
  obtain ⟨a, a0, v, z⟩ := h
  have e : ∀ l, a l ∈ W := fun l => by
    obtain ⟨P, -, p⟩ := v l
    rw [← p]
    exact eval₂_mem (fun _ _ => intCast_mem W _) m
  refine ⟨∑ l : Fin b, Polynomial.monomial l (⟨a l, e l⟩ : W), fun q => a0 (funext fun l => ?_), ?_⟩
  · have := congrArg (fun p => ((Polynomial.coeff p l : W) : K)) q
    simpa [Polynomial.coeff_monomial, Fin.val_inj] using this
  · rw [map_sum, ← z]
    exact Finset.sum_congr rfl fun l _ => Polynomial.aeval_monomial u
theorem w350271 {x : ι → K} {w : τ → K} (ind : AlgebraicIndependent F x) (top : adjoin F (range w) = ⊤) (h : ∀ t, IsAlgebraic (adjoin F (range x)) (w t)) :
    IsTranscendenceBasis F x := by
  have l : adjoin F (range w) ≤ (algebraicClosure (adjoin F (range x)) K).restrictScalars F := adjoin_le_iff.2 (range_subset_iff.2 fun t => mem_algebraicClosure_iff.2 (h t))
  exact ind.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_adjoin_iff_top.1 ⟨fun z => mem_algebraicClosure_iff.1 (l (top ▸ mem_top))⟩)
variable [Algebra K M] [IsScalarTower F K M] (i : L →ₐ[F] M) {x : ι → L}
theorem w862597 (h : AlgebraicIndependent K (i ∘ x)) : AlgebraicIndependent F x := AlgebraicIndependent.of_comp i (h.restrictScalars (algebraMap F K).injective)
variable (K x) in
theorem w470437 (P : MvPolynomial ι F) : aeval (i ∘ x) (map (algebraMap F K) P) = i (aeval x P) := by
  rw [aeval_map_algebraMap, comp_aeval_apply]
  rfl
end w258468.w743976
