import Mathlib

namespace w439130.w705092.w494574.v211053.w832700

open Module
open scoped TensorProduct

theorem w603838 {R R' S S' : Type} [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
    [Algebra R R'] [Algebra R S] [Algebra R' S'] [Algebra R S'] [IsScalarTower R R' S'] {κ : Type}
    (b : Basis κ R S) (φ : S →ₐ[R] S') (hli : LinearIndependent R' (φ ∘ b))
    (w217862 : Submodule.span R' (Set.range (φ ∘ b)) = ⊤) [Algebra.Smooth R S] : Algebra.Smooth R' S' := by
  let ψ : R' ⊗[R] S →ₐ[R'] S' :=
    Algebra.TensorProduct.lift (Algebra.ofId R' S') φ (fun _ _ => Commute.all _ _)
  let b' : Basis κ R' S' := Basis.mk hli (w217862 ▸ le_rfl)
  let w320200 : Basis κ R' (R' ⊗[R] S) := Algebra.TensorProduct.basis R' b
  have hψ : ∀ i, ψ (w320200 i) = b' i := by
    intro i
    simp [ψ, w320200, b', Algebra.TensorProduct.basis_apply]
  have w745081 : ψ.toLinearMap = (w320200.equiv b' (Equiv.refl κ)).toLinearMap :=
    w320200.ext fun i => by simp [hψ]
  have hbij : Function.Bijective ψ := by
    have h : (ψ : R' ⊗[R] S → S') = w320200.equiv b' (Equiv.refl κ) := by
      funext x
      exact LinearMap.congr_fun w745081 x
    rw [h]
    exact (w320200.equiv b' (Equiv.refl κ)).bijective
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofBijective ψ hbij)

end w439130.w705092.w494574.v211053.w832700
