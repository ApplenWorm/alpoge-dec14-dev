import P.M94713
import P.M01588

set_option autoImplicit false
namespace w675311

theorem w903227 : w090445 := fun _ _ _ _ G κ x h0 d =>
  ⟨w325207.w324956 G κ x h0 fun z => d (((MvPolynomial.eval x).map_det _).trans z), w325207.w815428 x⟩

end w675311
