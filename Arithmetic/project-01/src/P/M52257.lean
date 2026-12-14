import Mathlib

set_option autoImplicit false
namespace w258468.w177945.v050344
open MvPolynomial

theorem den {k K σ : Type} [Field k] [Field K] [Algebra k K] (y : σ → K) (f : K) : ∃ p ≠ (0 : MvPolynomial σ k),
    IsTranscendenceBasis k y → ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → (∀ i, y i ∈ O) →
      aeval y p * f ∈ O := by
  by_cases tb : IsTranscendenceBasis k y
  swap
  · exact ⟨1, one_ne_zero, fun h => absurd h tb⟩
  obtain ⟨c, c0, hc⟩ := (tb.isAlgebraic.isAlgebraic f).exists_integral_multiple
  obtain ⟨p, hp⟩ : ∃ p : MvPolynomial σ k, aeval y p = (c : K) := (Algebra.adjoin_range_eq_range_aeval k y).le c.2
  refine ⟨p, fun z => c0 (Subtype.ext ?_), fun _ O w628036 hy => ?_⟩
  · rw [← hp, z, map_zero]
    rfl
  have le : ∀ a : Algebra.adjoin k (Set.range y), (Algebra.adjoin k (Set.range y)).val.toRingHom a ∈ O.toSubring := fun a =>
    Algebra.adjoin_le (S := { O.toSubring.toSubsemiring with algebraMap_mem' := w628036 }) (by
      rintro _ ⟨i, rfl⟩
      exact hy i) a.2
  have h1 : IsIntegral O ((RingHom.id K) (c • f)) :=
    hc.map_of_comp_eq (T := O) (RingHom.codRestrict _ O.toSubring le) (RingHom.id K) (RingHom.ext fun _ => rfl)
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
  have h2 : (w : K) = c * f := hw
  rw [hp, ← h2]
  exact w.2

end w258468.w177945.v050344
