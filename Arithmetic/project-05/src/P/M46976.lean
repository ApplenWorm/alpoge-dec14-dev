module
public import P.M06618

@[expose] public section

namespace w439130.w859866
open NumberField

theorem w020059 : w860407 := by
  intro g
  unfold w023032
  rw [add_comm]
  refine (MvPolynomial.isHomogeneous_X _ _).mul ?_
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => ?_
  have hi' : i < 1 + g.natDegree := Finset.mem_range.mp hi
  have h := ((MvPolynomial.isHomogeneous_C (Fin 2) ((g.coeff i : ℤ) : 𝓞 ℚ)).mul
    ((MvPolynomial.isHomogeneous_X (𝓞 ℚ) (0 : Fin 2)).pow i)).mul
    ((MvPolynomial.isHomogeneous_X (𝓞 ℚ) (1 : Fin 2)).pow (g.natDegree - i))
  convert h using 1
  omega

end w439130.w859866
