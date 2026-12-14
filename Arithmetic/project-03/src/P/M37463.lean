module
public import P.M82382

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

theorem w309741.irreducible {k L : Type} [Field k] [Field L] [Algebra k L] {x y : L} {G : k[X][Y]}
    (h : w309741 x y G) : Irreducible G := by
  have := h.v245173
  have hirr : Irreducible (minpoly k⟮x⟯ y) := minpoly.irreducible (IsIntegral.of_finite k⟮x⟯ y)
  rw [h.v980292] at hirr
  exact h.monic.irreducible_of_irreducible_map _ _ hirr

end w439130.w250134
