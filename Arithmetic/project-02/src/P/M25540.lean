import P.M84505
import P.M59399

namespace w439130.v240138.w692647.w507472
open NumberField Module IntermediateField
variable {F E K : Type} [Field F] [Field E] [Field K]

theorem v075329 (φ : F →+* K) (σ : E →+* K) (h : ∀ x, φ x ∈ Set.range σ) : ∃ ι : F →+* E, ∀ x, σ (ι x) = φ x := by
  choose f hf using h
  exact ⟨{ toFun := f
           map_one' := σ.injective (by simp [hf])
           map_mul' := fun x y => σ.injective (by simp [hf])
           map_zero' := σ.injective (by simp [hf])
           map_add' := fun x y => σ.injective (by simp [hf]) }, hf⟩

theorem w713092 [NumberField F] [NumberField E] [CharZero K] (φ : F →+* K) (σ : E →+* K)
    (h : ∀ i, φ (finBasis ℚ F i) ∈ Set.range σ) : ∃ ι : F →+* E, ∀ x, σ (ι x) = φ x := by
  refine v075329 φ σ fun x => ?_
  choose f hf using h
  refine ⟨∑ i, (finBasis ℚ F).repr x i • f i, ?_⟩
  conv_rhs => rw [← (finBasis ℚ F).sum_repr x]
  simp only [map_sum, map_rat_smul, hf]

theorem v973109 [NumberField E] (σ : E →+* K) (v : FinitePlace E) :
    ∃ W : ValuationSubring K, ∀ a, σ a ∈ W ↔ v a ≤ 1 := by
  obtain ⟨A, h, loc⟩ := IsLocalRing.exists_factor_valuationRing (σ.comp (w478512.w780388.ring v).subtype)
  refine ⟨A, fun x => ⟨fun m => ?_, fun m => h ⟨x, m⟩⟩⟩
  change x ∈ w478512.w780388.ring v
  refine ((w478512.w780388.ring v).mem_or_inv_mem x).elim id fun i => ?_
  by_cases x0 : x = 0
  · exact x0 ▸ zero_mem _
  have u : IsUnit (⟨x⁻¹, i⟩ : w478512.w780388.ring v) := loc.1 _ (.of_mul_eq_one ⟨σ x, m⟩ (Subtype.ext (by
    change σ x⁻¹ * σ x = 1
    rw [← map_mul, inv_mul_cancel₀ x0, map_one])))
  have := ((w478512.w780388.ring v).valuation_eq_one_iff _).1 u
  rw [map_inv₀, inv_eq_one] at this
  exact (ValuationSubring.valuation_le_one_iff _ _).1 this.le

theorem w693740 (F : Type) [Field F] [NumberField F] [Algebra F K] [Algebra.IsAlgebraic F K] (s : Finset K) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (σ : E →ₐ[F] K), ↑s ⊆ Set.range σ := by
  have : FiniteDimensional F (adjoin F (s : Set K)) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  exact ⟨adjoin F (s : Set K), inferInstance, .of_module_finite F _, inferInstance, (adjoin F (s : Set K)).val,
    fun x hx => ⟨⟨x, subset_adjoin F _ hx⟩, rfl⟩⟩

theorem v328050 {X Y : Type} (σ : E →+* K) (T : Finset Y) (c : Y → K) {μ : X → E}
    (h : ∀ v, ∃ Δ ∈ T, σ (μ v) = c Δ) : (Set.range μ).Finite := by
  refine ((T.finite_toSet.image c).preimage σ.injective.injOn).subset ?_
  rintro _ ⟨v, rfl⟩
  obtain ⟨Δ, m, e⟩ := h v
  exact ⟨Δ, m, e.symm⟩

end w439130.v240138.w692647.w507472
