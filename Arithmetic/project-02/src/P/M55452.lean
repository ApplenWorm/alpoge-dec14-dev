module
public import P.M26425
public import P.M06747

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry

section

attribute [-instance] w596018.v398430

private theorem w957515 (b : Fin 2)
    (e : Γ(w256029, w702092 b) ≃+* Polynomial ℚ) :
    IsRegularRing Γ(w256029, (w337898 b).1) :=
  IsRegularRing.of_ringEquiv e.symm

private theorem w835508 (U : w256029.affineOpens)
    [IsRegularRing Γ(w256029, U.1)] (y : w256029) (hy : y ∈ U.1) :
    IsRegularLocalRing (w256029.presheaf.stalk y) := by
  let p := (U.2.primeIdealOf ⟨y, hy⟩).asIdeal
  let := w256029.presheaf.algebra_section_stalk (⟨y, hy⟩ : U.1)
  have := U.2.isLocalization_stalk ⟨y, hy⟩
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
      (w256029.presheaf.stalk (⟨y, hy⟩ : U.1))).toRingEquiv

theorem w995366 : w065345 := by
  intro h y
  obtain hy | hy := w474828 y
  · obtain ⟨e, -⟩ := h 0
    have := w957515 0 e
    exact w835508 (w337898 0) y hy
  · obtain ⟨e, -⟩ := h 1
    have := w957515 1 e
    exact w835508 (w337898 1) y hy

end

end w439130.V.w052580
