module
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section
namespace w439130.v875870.w677755

open IntermediateField.algebraAdjoinAdjoin in
theorem w399840 {k K ι : Type*} [Field k] [Field K] [Algebra k K] {τ : ι → K}
    (hτ : AlgebraicIndependent k τ) {L : IntermediateField k K} (hL : L = IntermediateField.adjoin k (Set.range τ))
    {f : K} (hf : ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → (∀ i, τ i ∈ O) → f ∈ O) :
    ((Algebra.trace L K f : L) : K) ∈ Algebra.adjoin k (Set.range τ) := by
  classical
  subst hL
  set A := Algebra.adjoin k (Set.range τ)
  by_cases hfin : FiniteDimensional (IntermediateField.adjoin k (Set.range τ)) K
  swap
  · rw [Algebra.trace_eq_zero_of_not_exists_basis _ fun ⟨s, ⟨b⟩⟩ => hfin (Module.Finite.of_basis b)]
    exact zero_mem A
  let s : Set K := Set.range τ ∪ Set.range (algebraMap k K)
  have hle : Subring.closure s ≤ A.toSubring := Subring.closure_le.mpr <|
    Set.union_subset (Algebra.subset_adjoin) (by rintro _ ⟨c, rfl⟩; exact A.algebraMap_mem c)
  have hmem : f ∈ (⨅ V : {V : ValuationSubring K // s ⊆ V.toSubring}, V.1.toSubring) :=
    Subring.mem_iInf.mpr fun V => hf V.1 (fun c => V.2 (Or.inr ⟨c, rfl⟩)) (fun i => V.2 (Or.inl ⟨i, rfl⟩))
  rw [iInf_valuationSubring_superset] at hmem
  have hfA : IsIntegral A f :=
    IsIntegral.map_of_comp_eq (ψ := RingHom.id K)
      ((Subring.closure s).subtype.codRestrict A fun x => hle x.2) (by ext; rfl) hmem
  have w592256 := Algebra.isIntegral_trace (L := IntermediateField.adjoin k (Set.range τ)) hfA
  have : IsIntegrallyClosed A := .of_equiv hτ.aevalEquiv.toRingEquiv
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp w592256
  rw [← hy, IntermediateField.algebraAdjoinAdjoin.coe_algebraMap]
  exact y.2

end w439130.v875870.w677755
