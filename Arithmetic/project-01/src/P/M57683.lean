import Mathlib
set_option autoImplicit false

namespace w341306.w886707
open Polynomial IntermediateField
variable (K₀ : Type) {K Ω : Type} [Field K₀] [Field Ω] [Algebra K₀ Ω] [Algebra.IsAlgebraic K₀ Ω]

theorem v010477 {W : Set Ω} (h : W.Finite) : ∃ T : Set K₀, T.Finite ∧ ∀ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K₀ Ω t ∈ O) → ∀ x ∈ W, x ∈ O := by
  refine ⟨⋃ x ∈ W, (minpoly K₀ x).coeffs, h.biUnion fun _ _ => Finset.finite_toSet _, fun O o x m => ?_⟩
  obtain ⟨q, e, -, w097175⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap O Ω) ((lifts_iff_coeff_lifts _).2 fun n => by
    refine ⟨⟨algebraMap K₀ Ω ((minpoly K₀ x).coeff n), ?_⟩, (coeff_map _ n).symm⟩
    by_cases z : (minpoly K₀ x).coeff n = 0
    · rw [z, map_zero]
      exact O.zero_mem
    · exact o _ (Set.mem_biUnion m (coeff_mem_coeffs z))) ((minpoly.monic (Algebra.IsIntegral.isIntegral (R := K₀) x)).map (algebraMap K₀ Ω))
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O) (x := x) ⟨q, w097175, by rw [← eval_map, e, eval_map_algebraMap, minpoly.aeval]⟩
  exact y.2

variable (K) [Field K] [Algebra K₀ K] [Algebra K Ω] [IsScalarTower K₀ K Ω] [FiniteDimensional K₀ K]
theorem v062926 : ∃ W : Set Ω, W.Finite ∧ ∀ O : ValuationSubring Ω, (∀ x ∈ W, x ∈ O) → ∀ σ : Ω ≃ₐ[K₀] Ω, (∀ x ∈ O, O.valuation (σ x - x) < 1) →
    ∃ τ : Ω ≃ₐ[K] Ω, (τ : Ω → Ω) = σ := by
  let b := Module.finBasis K₀ K
  refine ⟨⋃ i, insert (algebraMap K Ω (b i)) ((fun c => (c - algebraMap K Ω (b i))⁻¹) '' (minpoly K₀ (algebraMap K Ω (b i))).rootSet Ω),
    Set.finite_iUnion fun i => ((rootSet_finite _ _).image _).insert _, fun O o σ h => ⟨⟨σ.toRingEquiv, σ.map_mul', σ.map_add', ?_⟩, rfl⟩⟩
  refine LinearMap.congr_fun (b.ext (f₁ := σ.toLinearMap ∘ₗ (IsScalarTower.toAlgHom K₀ K Ω).toLinearMap) (f₂ := (IsScalarTower.toAlgHom K₀ K Ω).toLinearMap)
    fun i => sub_eq_zero.1 (by_contra fun n => ?_))
  have u := h _ (o _ (Set.mem_iUnion.2 ⟨i, .inl rfl⟩))
  have w := (O.valuation_le_one_iff _).2 (o _ (Set.mem_iUnion.2 ⟨i, .inr ⟨σ (algebraMap K Ω (b i)), (mem_rootSet_of_ne
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _))).2 (by rw [aeval_algHom_apply, minpoly.aeval, map_zero]), rfl⟩⟩))
  rw [map_inv₀] at w
  exact u.not_ge ((inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero O.valuation).2 n))).1 w)
theorem v957260 (y : Ω) : (minpoly K₀ y).natDegree ≤ Module.finrank K₀ K * (minpoly K y).natDegree := by
  have i : IsIntegral K y := (Algebra.IsIntegral.isIntegral (R := K₀) y).tower_top
  have := adjoin.finiteDimensional i
  have := Module.Finite.trans (R := K₀) K K⟮y⟯
  rw [← adjoin.finrank i, Module.finrank_mul_finrank]
  exact (congrArg natDegree (minpoly.algHom_eq (K⟮y⟯.val.restrictScalars K₀) Subtype.val_injective (AdjoinSimple.gen K y))).trans_le (minpoly.natDegree_le _)
omit [FiniteDimensional K₀ K] in
theorem up (M₀ : IntermediateField K₀ Ω) [FiniteDimensional K₀ M₀] : ∃ M : IntermediateField K Ω, FiniteDimensional K M ∧ ∀ y ∈ M₀, y ∈ M := by
  let b := Module.finBasis K₀ M₀
  refine ⟨adjoin K (Set.range fun i => (b i : Ω)), finiteDimensional_adjoin fun y _ => (Algebra.IsIntegral.isIntegral (R := K₀) y).tower_top, fun y m => ?_⟩
  have e := congrArg M₀.val (b.sum_repr ⟨y, m⟩)
  rw [map_sum] at e
  refine Set.mem_of_eq_of_mem e.symm (sum_mem fun i _ => ?_)
  rw [map_smul, ← algebraMap_smul K]
  exact smul_mem _ (subset_adjoin K (Set.range fun i => (b i : Ω)) ⟨i, rfl⟩)
end w341306.w886707
