import Mathlib
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry in
theorem w249175.P.w783887.ext {R : CommRingCat} {Y : Scheme} {P Q : Spec R ⟶ Y} {U : Y.Opens} (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) (h' : ⊤ ≤ Q ⁻¹ᵁ U)
    (e : ∀ s, (Scheme.ΓSpecIso R).hom (P.appLE U ⊤ h s) = (Scheme.ΓSpecIso R).hom (Q.appLE U ⊤ h' s)) : P = Q := by
  have : P.appLE U ⊤ h = Q.appLE U ⊤ h' := (cancel_mono (Scheme.ΓSpecIso R).hom).1 (CommRingCat.hom_ext (RingHom.ext e))
  rw [← cancel_epi (Spec R).isoSpec.inv, ← IsAffineOpen.fromSpec_top, ← hU.SpecMap_appLE_fromSpec P _ h, ← hU.SpecMap_appLE_fromSpec Q _ h', this]
