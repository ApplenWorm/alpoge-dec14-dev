module
public import P.M26827
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace w439130.w843312

namespace w997944

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w287904 (t : K) (O : ValuationSubring K) :
    Set.range (algebraMap k K) ∪ {t} ⊆ (O.toSubring : Set K) ↔ w358831 k K O ∧ t ∈ O := by
  simp only [Set.union_subset_iff, Set.singleton_subset_iff, Set.range_subset_iff]
  rfl

theorem w809040 (t x : K) :
    x ∈ w848205 k K t ↔ x ∈ integralClosure (Subring.closure (Set.range (algebraMap k K) ∪ {t})) K := by
  rw [← Subalgebra.mem_toSubring, ← iInf_valuationSubring_superset, Subring.mem_iInf]
  refine ⟨fun h V ↦ ?_, fun h O hO ht ↦ ?_⟩
  · obtain ⟨hc, ht⟩ := (w287904 t V.1).1 V.2
    exact h V.1 hc ht
  · exact h ⟨O, (w287904 t O).2 ⟨hO, ht⟩⟩

end w997944

open w997944 in
theorem w362862 : w997944 := by
  intro k K _ _ _ t x
  rw [w809040, ← Algebra.adjoin_eq_ring_closure, mem_integralClosure_iff]
  exact Iff.rfl

end w439130.w843312
