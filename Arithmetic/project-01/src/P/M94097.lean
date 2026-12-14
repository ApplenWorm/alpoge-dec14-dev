import P.M06476
import P.M74613
import P.M39144

namespace w239205.T

open CategoryTheory AlgebraicGeometry Matrix w217432
variable {p : Fin 6 → ℂ × ℂ} {M : w870640} {e : w340002 →+* ℂ} {B : w589644 M} {σ τ : RingAut ℂ}
variable {w : B.X ⟶ B.X}

theorem w488465 (e : w340002 →+* ℂ) {K : w870640} {σ : RingAut ℂ} (hσ : ∀ x ∈ K, σ (e x) = e x) :
    ∃ g : v419327 K, ∀ x, σ (e x) = e (g.1 x) := by
  have : IsAlgClosure ℚ w340002 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ w340002 := IsAlgClosure.isGalois ℚ w340002
  let _ : Algebra w340002 ℂ := e.toAlgebra
  have : IsScalarTower ℚ w340002 ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let ψ : w340002 →ₐ[ℚ] ℂ := (σ.toRingHom.comp e).toRatAlgHom
  have k : ∀ x, σ (e x) = e (ψ.restrictNormal' w340002 x) := fun x =>
    (ψ.restrictNormal_commutes w340002 x).symm
  exact ⟨⟨(ψ.restrictNormal' w340002).toRingEquiv, fun x hx =>
    e.injective ((k x).symm.trans (hσ x hx))⟩, k⟩

theorem w509223 (hσ : ∀ z ∈ M, σ (e z) = e z) :
    (σ : ℂ →+* ℂ).comp (e.comp (algebraMap M w340002)) = e.comp (algebraMap M w340002) :=
  RingHom.ext fun z => hσ z z.2

end w239205.T
