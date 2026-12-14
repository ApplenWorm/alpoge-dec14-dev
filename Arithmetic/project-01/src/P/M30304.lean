import P.M97261
import P.M80337
import P.M06476
import P.M74613
import P.M82723

namespace w201609.W.w700302

open w217432 v790910 Filter
variable {K : w870640} {M X : Type} [AddCommGroup M] {F : Set w340002} {U V : Subgroup (v419327 K)} {S : Finset w340002}
  {g g' h h' : v419327 K}

theorem w625217 (z : w340002) : (Set.range fun g : v419327 K => g.1 z).Finite := by
  have hz : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
  refine ((minpoly ℚ z).rootSet_finite w340002).subset ?_
  rintro _ ⟨g, rfl⟩
  rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hz)]
  have := Polynomial.aeval_algHom_apply (g.1 : w340002 →+* w340002).toRatAlgHom z (minpoly ℚ z)
  rw [minpoly.aeval, map_zero] at this
  exact this

end w201609.W.w700302
