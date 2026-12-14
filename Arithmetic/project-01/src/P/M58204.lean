import P.M98976
import P.M89297
import P.M66894
import P.M74613
import P.M82723

namespace w242173

open w217432
variable {p : ℕ} [Fact p.Prime]

theorem w368572 {Ω : Type} [Field Ω] [CharZero Ω] (e e' : w340002 →+* Ω) :
    ∃ σ : RingAut w340002, ∀ z, e (σ z) = e' z := by
  have : IsAlgClosure ℚ w340002 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ w340002 := IsAlgClosure.isGalois ℚ w340002
  let _ : Algebra w340002 Ω := e.toAlgebra
  have : IsScalarTower ℚ w340002 Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact ⟨(e'.toRatAlgHom.restrictNormal' w340002).toRingEquiv,
    fun z => e'.toRatAlgHom.restrictNormal_commutes w340002 z⟩

end w242173
