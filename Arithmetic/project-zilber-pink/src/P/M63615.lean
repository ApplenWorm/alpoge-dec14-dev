import Mathlib

set_option autoImplicit false

namespace w581521.v974137.T
open Polynomial

theorem w566315 {R κ : Type*} [CommRing R] [Field κ] [Algebra R κ] {f : κ}
    (h : ∀ O : ValuationSubring κ, (∀ a, algebraMap R κ a ∈ O) → f ∈ O) : IsIntegral R f := by
  have e := iInf_valuationSubring_superset (s := Set.range (algebraMap R κ))
  have m : f ∈ (integralClosure (Subring.closure (Set.range (algebraMap R κ))) κ).toSubring := by
    rw [← e]; exact Subring.mem_iInf.mpr fun O => h O.1 fun a => O.2 ⟨a, rfl⟩
  rw [← RingHom.coe_range, Subring.closure_eq] at m
  obtain ⟨P, hP, h0⟩ := m
  obtain ⟨Q, rfl, -, hQ⟩ := lifts_and_natDegree_eq_and_monic
    (map_surjective _ (algebraMap R κ).rangeRestrict_surjective P) hP
  exact ⟨Q, hQ, by rwa [eval₂_map] at h0⟩

theorem w090660 {R κ : Type*} [CommRing R] [Field κ] [Algebra R κ] {f : κ} (h : IsIntegral R f)
    (O : ValuationSubring κ) (hO : ∀ a, algebraMap R κ a ∈ O) : f ∈ O := by
  obtain ⟨P, hP, h0⟩ := h
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O) (K := κ) (x := f)
    ⟨P.map ((algebraMap R κ).codRestrict O.toSubring hO), hP.map _, by rw [eval₂_map]; exact h0⟩
  exact y.2

end w581521.v974137.T
