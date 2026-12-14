import P.M82723

namespace v790910

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain w217432
open scoped DualNumber Polynomial
variable {K F : w870640}
section w681870

open Classical in
noncomputable def ev {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure w236420 {X : w589644 F} {σ : F →+* ℂ} {I : Type} [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ w300491 X σ) : Prop where
  surj : Function.Surjective u
  w499379 : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).v207258 ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => ev (u z).v207258 V s) {z | ⊤ ≤ (u z).v207258 ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).v207258 ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => ev (u z).v207258 U (t i)) (ContinuousLinearMap.id ℂ (I → ℂ)) 0

variable [NumberField F] [NumberField K]
end w681870

variable [NumberField F]
end v790910
