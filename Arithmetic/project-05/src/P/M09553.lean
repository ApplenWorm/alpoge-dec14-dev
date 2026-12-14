module

public import P.M29757

@[expose] public section

namespace w387988

open w351061

theorem w419375 : w084471 := by
  intro ε K K' hK h a b c ha hb hab hc
  exact (h a b c ha hb hab hc).trans (mul_le_mul_of_nonneg_right hK (by positivity))

end w387988
