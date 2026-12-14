import P.M47711
import P.M37723
import P.M11928
import P.M68833
import P.M33116

namespace w439130.w772194

theorem w294528 : w840785 :=
  w029232 w733592.w352206 w119210 w036514

theorem w323190 : w536342 := by
  intro k _ _ _ N G hG h F _ _ _
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  exact w294528 k N G (IntermediateField.fg_of_noetherian _) hG h F

theorem w603935 : w394514 :=
  w363586 w733592.w352206 w119210 w594052

theorem w862873 : w893138 := w783218 w733592.w401514 w119210

end w439130.w772194
