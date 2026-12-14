import P.M08415
import P.M39887

noncomputable section
namespace w439130.w906888.w731238.w853034
open w357961.w560388.w846893 w357961.w560388.w846893.w458571 MvPolynomial

theorem w784130 : w909264 := by
  intro p _ ι _ _ dep c A _ hp z l i x
  rw [w340274, Algebra.algebraMap_self, RingHom.id_apply]
  refine w621345 (fun k hk => ?_) x
  rw [WittVector.map_coeff, w129107 hp l i hk, RingHom.coe_coe, map_pow, w695311, w474281,
    w615741 hp]
  rfl

end w439130.w906888.w731238.w853034
