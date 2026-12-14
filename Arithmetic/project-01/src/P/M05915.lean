import Mathlib
set_option autoImplicit false

namespace w341306.w678882
open Polynomial IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
theorem w043705 {E : Type} [Field E] (O : ValuationSubring Ω) (φ : E →+* Ω) (a : E) : (O.comap φ).valuation a < 1 ↔ O.valuation (φ a) < 1 := by
  simp only [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]
theorem w391106 (O : ValuationSubring Ω) {σ : Ω ≃ₐ[K] Ω} (h : ∀ x ∈ O, O.valuation (σ x - x) < 1) (ρ : Ω ≃ₐ[K] Ω) :
    ∀ x ∈ O.comap (ρ : Ω →+* Ω), (O.comap (ρ : Ω →+* Ω)).valuation ((ρ⁻¹ * σ * ρ) x - x) < 1 := fun x hx => by
  rw [w043705]
  simpa using h _ hx
theorem v817048 {S : Set Ω} {σ : Ω ≃ₐ[K] Ω} (h : ∀ y ∈ S, σ y = y) {y : Ω} (m : y ∈ adjoin K S) : σ y = y := by
  induction m using adjoin_induction with
  | mem y hy => exact h y hy
  | algebraMap c => exact σ.commutes c
  | add _ _ _ _ a b => rw [map_add, a, b]
  | mul _ _ _ _ a b => rw [map_mul, a, b]
  | inv _ _ a => rw [map_inv₀, a]
variable [IsAlgClosure K Ω] (s : Finset Ω)
theorem w022064 {z : Ω} (h : z ∈ ⋃ y ∈ s, (minpoly K y).rootSet Ω) : ∃ y ∈ s, ∃ ρ : Ω ≃ₐ[K] Ω, ρ y = z := by
  obtain ⟨y, m, h⟩ := Set.mem_iUnion₂.1 h
  exact ⟨y, m, minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic y) (aeval_eq_zero_of_mem_rootSet h)⟩
theorem v460242 : FiniteDimensional K (adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω)) := by
  have : Finite (⋃ y ∈ s, (minpoly K y).rootSet Ω) := s.finite_toSet.biUnion fun y _ => rootSet_finite _ _
  exact finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
variable [CharZero K]
theorem w670872 : IsGalois K (adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω)) := by
  have : Normal K (adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω)) := normal_iff_forall_map_le'.2 fun σ => by
    rw [adjoin_map]
    refine adjoin.mono _ _ _ ?_
    rintro _ ⟨z, h, rfl⟩
    obtain ⟨y, m, h⟩ := Set.mem_iUnion₂.1 h
    exact Set.mem_iUnion₂.2 ⟨y, m, rootSet_mapsTo (σ : Ω →ₐ[K] Ω) h⟩
  exact ⟨⟩
theorem v857391 : Module.finrank K (adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω)) ≤ ∏ y ∈ s, (minpoly K y).natDegree.factorial := by
  have := v460242 (K := K) s
  have := w670872 (K := K) s
  rw [← IsGalois.card_aut_eq_finrank, ← Finset.prod_coe_sort]
  refine (Nat.card_le_card_of_injective (fun σ (y : s) => MulAction.toPerm (β := (minpoly K y.1).rootSet (adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω))) σ) fun σ τ e => ?_).trans ?_
  · refine AlgEquiv.coe_algHom_injective (adjoin_algHom_ext K fun z h => ?_)
    obtain ⟨y, m, q⟩ := Set.mem_iUnion₂.1 h
    have u : (⟨z, subset_adjoin _ _ h⟩ : adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω)) ∈ (minpoly K y).rootSet _ :=
      mem_rootSet.2 ⟨(mem_rootSet.1 q).1, (aeval_algebraMap_eq_zero_iff Ω _ _).1 (mem_rootSet.1 q).2⟩
    exact congrArg Subtype.val (DFunLike.congr_fun (congrFun e ⟨y, m⟩) ⟨_, u⟩)
  · rw [Nat.card_pi]
    exact Finset.prod_le_prod fun y _ => Nat.card_perm.trans_le (Nat.factorial_le (ncard_rootSet_le _ _))
omit [CharZero K] in
theorem v510590 (M : IntermediateField K Ω) : IsAlgClosure M Ω := ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) M⟩
end w341306.w678882
