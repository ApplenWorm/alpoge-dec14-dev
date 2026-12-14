import P.M95339

namespace w242173.K

open Complex ComplexConjugate
open w217432

theorem w884367 (e : w340002 →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) : ∃ y, e y = x := by
  let _ : Algebra w340002 ℂ := e.toAlgebra
  have : IsScalarTower ℚ w340002 ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h1 : IsIntegral w340002 x := (h.tower_top w340002).isIntegral
  exact minpoly.mem_range_of_degree_eq_one w340002 x
    (IsAlgClosed.degree_eq_one_of_irreducible w340002 (minpoly.irreducible h1))

end w242173.K
