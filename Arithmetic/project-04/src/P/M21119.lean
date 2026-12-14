module
public import P.M17540

@[expose] public section

namespace w439130.V.w052580

theorem w230912 : w111813 := by
  intro w845615 hDiv w092569 w140347 k K _ _ _ _ n m A hA w592256 ω hω q
  obtain ⟨y, w415551, hgen⟩ := hA.2.2.2 q
  by_cases hex : ∃ p : PrimeSpectrum A, p ≤ q ∧ p.asIdeal.height = 1
  · have key : ∀ p : PrimeSpectrum A, p ≤ q → p.asIdeal.height = 1 →
        ∃ h ∈ w730142 A p,
          ω = h • (PiTensorProduct.tprod K fun _ => w172914 k n y : w187923 k K n m) := by
      intro p hpq hp
      obtain ⟨O, hO, w970075⟩ := hDiv k K n A hA w592256 p hp
      have hreg := hω O hO
      rw [w970075] at hreg
      exact w092569 k K n m A q y w415551 hgen p hpq ω hreg
    obtain ⟨p₀, w829768, hp₀⟩ := hex
    obtain ⟨h, -, hh⟩ := key p₀ w829768 hp₀
    by_cases hW : (PiTensorProduct.tprod K fun _ => w172914 k n y : w187923 k K n m) = 0
    · refine ⟨0, Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, ?_⟩
      rw [hh, hW, smul_zero, Finset.univ_eq_empty, Finset.sum_empty]
    · have hmem : h ∈ w730142 A q := by
        refine w845615 k K n A hA q h fun p hpq hp => ?_
        obtain ⟨h', hh', w399353⟩ := key p hpq hp
        have heq : h' = h := smul_left_injective K hW (w399353.symm.trans hh)
        exact heq ▸ hh'
      refine ⟨1, fun _ => h, fun _ _ => y, fun _ => hmem, fun _ _ i => w415551 i, ?_⟩
      rw [hh, Fin.sum_univ_one]
  · have w264725 : ∀ z : K, z ∈ w730142 A q := fun z =>
      w845615 k K n A hA q z fun p hpq hp => absurd ⟨p, hpq, hp⟩ hex
    obtain ⟨t, c, z, -, -, hrep⟩ := w140347 k K n m ω
    exact ⟨t, c, z, fun _ => w264725 _, fun _ _ _ => w264725 _, hrep⟩

end w439130.V.w052580
