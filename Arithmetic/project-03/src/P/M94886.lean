module
public import P.M04309

@[expose] public section

namespace w439130.v447140
open MvPolynomial

theorem w126223 : w000119 3 (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ) := by
  refine ⟨w610865.1, ?_⟩
  simp only [map_mul, map_add, MvPolynomial.map_X]
  have nd : ∀ (p q : MvPolynomial (Fin 2) ℚ) (v : Fin 2 → ℚ), eval v p = 0 → eval v q = 1 → ¬ p ∣ q := by
    intro p q v hp hq h
    have h' := map_dvd (eval v) h
    rw [hp, hq, zero_dvd_iff] at h'
    exact one_ne_zero h'
  have h0 : Irreducible (X 0 : MvPolynomial (Fin 2) ℚ) := X_prime.irreducible
  have h1 : Irreducible (X 1 : MvPolynomial (Fin 2) ℚ) := X_prime.irreducible
  have hs : Irreducible (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) := by
    have w713276 : (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 := fun h => by
      have h' := congrArg (eval ![1, 0]) h
      simp at h'
    refine irreducible_of_totalDegree_eq_one
      (((isHomogeneous_X _ _).add (isHomogeneous_X _ _)).totalDegree w713276) fun x hx => ?_
    rcases eq_or_ne x 0 with rfl | hx0
    · exact absurd (MvPolynomial.ext _ _ fun i => (zero_dvd_iff.mp (hx i)).trans (by simp)) w713276
    · exact hx0.isUnit
  refine squarefree_mul_iff.mpr ⟨IsRelPrime.mul_left (h0.isRelPrime_iff_not_dvd.mpr ?_)
    (h1.isRelPrime_iff_not_dvd.mpr ?_), squarefree_mul_iff.mpr ⟨h0.isRelPrime_iff_not_dvd.mpr ?_,
    h0.squarefree, h1.squarefree⟩, hs.squarefree⟩
  · exact nd _ _ ![0, 1] (by simp) (by simp)
  · exact nd _ _ ![1, 0] (by simp) (by simp)
  · exact nd _ _ ![0, 1] (by simp) (by simp)

end w439130.v447140
