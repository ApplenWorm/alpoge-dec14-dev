import P.M66892
import P.M86607
import P.M22567
import P.M02416
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w476069.w413174
open Matrix w581521.L v011509
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {Λ Λ' : v574918 l} {ν μ ρ q q' : Fin l → ℤ}
section
variable {R : Type} [CommRing R] {A : Subring R} {g g' : w427199 n R} {ϖ : Rˣ}
variable {R' : Type} [CommRing R'] (φ : R →+* R')
end
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ} {g g' b : w427199 n K} (φ : w931262 O ϖ)
include φ
variable (γ' : w207723 H O.toSubring)
include γ'
omit φ γ'
theorem w452280 : w380013.w475937 := fun _ _ _ σ => σ.w226299.v817128 fun c h => ⟨h.1, fun _ K _ _ _ ι ok _ =>
  w541907 ⟨(h.2 c le_rfl K ok.unit').1, (h.2 c le_rfl K ok.unit').2⟩ ι⟩
end w581521.w476069.w413174
