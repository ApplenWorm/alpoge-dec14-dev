module
public import P.M15964

@[expose] public section

namespace w439130.w611278.v100749

universe u

theorem w209906 : w761884.{u} := by
  intro w559697 ι B _ _ _ C d _
  have : Module.Finite B (C.w189907 0 d) := (w559697 ι B C 0 d).2
  have : Module.FinitePresentation B (C.w582376 d) := Module.finitePresentation_of_finite _ _
  exact ⟨Module.Flat.projective_of_finitePresentation, inferInstance⟩

end w439130.w611278.v100749
