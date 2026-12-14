import P.M94713
import P.M01588

set_option autoImplicit false
namespace w675311

theorem w214817 : w090445 → w504069 := fun h N c k _ G κ x h0 d =>
  w325207.v113605 G κ x h0 (fun z => d (((MvPolynomial.eval x).map_det _).trans z)) (h N c k G κ x h0 d).1 ((h N c k G κ x h0 d).2 _)

end w675311
