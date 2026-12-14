module

public import P.M12866
public import P.M20817

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace w439130.w056416

open Matrix

theorem w384510 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ w652666 (w197299 U Y) :=
  w606751.w153885.w143845 g Y hY

end w439130.w056416
