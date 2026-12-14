module
public import P.M05035

@[expose] public section

namespace w439130.w966260.w930355
open MvPolynomial

theorem w509024 : v389074 := by
  intro R ι _ _ D v P
  classical
  induction P using MvPolynomial.induction_on
  next a => simp [Derivation.map_algebraMap]
  next p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  next p i hp =>
    have h1 : ∀ o, aeval v (pderiv o (p * X i)) * D (v o) =
        v i * (aeval v (pderiv o p) * D (v o)) + if o = i then aeval v p * D (v i) else 0 := by
      intro o
      rw [Derivation.leibniz, pderiv_X]
      by_cases h : o = i
      · subst h
        simp
        ring
      · simp [Pi.single_apply, Ne.symm h, h]
        ring
    rw [Finset.sum_congr rfl fun o _ => h1 o, Finset.sum_add_distrib, ← Finset.mul_sum, ← hp]
    simp [Derivation.leibniz]
    ring

end w439130.w966260.w930355
