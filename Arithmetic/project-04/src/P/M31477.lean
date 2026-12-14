import P.M16746
import P.M87110
set_option autoImplicit false
namespace w258468.w198629.Y
open MvPolynomial Set IntermediateField GT w803620
theorem w352298 (w269440 : w803620.w642110) (w102785 : w803620.w866873) (sub : w803620.w456900) (w807418 : w803620.w825979) (w384715 : w803620.w860388) : w258468.Y.w642896 := by
  intro k F L _ _ _ _ _ _ _ _ F' L' π σ _ _ _ _ _ _ R η p w w' w755021 w643800 le w234211 w937329 w465623 w760190 w744206 w719367 w057762 hd gt
  letI : Algebra k L' := ((algebraMap F' L').comp (algebraMap k F')).toAlgebra
  haveI : IsScalarTower k F' L' := .of_algebraMap_eq fun _ => rfl
  have h0 : ∀ P : MvPolynomial π k, aeval η P = 0 → aeval p P = 0 := fun P e => RingHom.mem_ker.1 (le (RingHom.mem_ker.2 e))
  obtain ⟨Y, hY⟩ := w023148.v072991 p w643800
  by_cases e : ∀ P : MvPolynomial π k, aeval p P = 0 → aeval η P = 0
  · exact w549969 sub w807418 w643800 h0 w234211 w937329 w465623 w760190 w744206 w719367 w057762 hd gt hY e
  · push_neg at e
    exact w191938 w269440 w102785 sub w807418 w384715 w755021 w643800 h0 w234211 w937329 w465623 w760190 w744206 w719367 w057762 hd gt hY e
end w258468.w198629.Y
