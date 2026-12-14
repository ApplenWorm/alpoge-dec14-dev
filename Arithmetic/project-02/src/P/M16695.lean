import P.M56513

namespace w630365

open CategoryTheory AlgebraicGeometry

theorem w858135 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) :
    ∃ I : Ideal R, ∀ (S : Type) [CommRing S] (f : R →+* S), ⊤ ≤ (w756521 f ≫ P) ⁻¹ᵁ U ↔ I.map f = ⊤ := by
  let Z : Set (PrimeSpectrum R) := ((P ⁻¹ᵁ U : Set (Spec (.of R))))ᶜ
  have w512847 : IsClosed Z := (P ⁻¹ᵁ U).isOpen.isClosed_compl
  have w147078 : PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal Z : Set R) = Z := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, w512847.closure_eq]
  refine ⟨PrimeSpectrum.vanishingIdeal Z, fun S _ f => ?_⟩
  have key : ∀ q : PrimeSpectrum S, q ∈ (w756521 f ≫ P) ⁻¹ᵁ U ↔
      ¬ Ideal.map f (PrimeSpectrum.vanishingIdeal Z) ≤ q.asIdeal := by
    intro q
    rw [Ideal.map_le_iff_le_comap]
    have : q ∈ (w756521 f ≫ P) ⁻¹ᵁ U ↔ PrimeSpectrum.comap f q ∉ Z :=
      ⟨fun h h' => h' h, fun h => not_not.1 h⟩
    rw [this]
    conv_lhs => rw [← w147078, PrimeSpectrum.mem_zeroLocus]
    exact Iff.rfl
  constructor
  · intro h
    by_contra w713276
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ w713276
    exact (key ⟨M, hM.isPrime⟩).1 (h (Set.mem_univ _)) hle
  · intro h q _
    exact (key q).2 fun hle => q.2.ne_top (eq_top_iff.2 (h ▸ hle))

end w630365
