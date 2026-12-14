import P.M55637

namespace w439130.w906888.w735106
open w357961

theorem w678458 : w644991 := by
  intro p _ q hq
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  rw [CharP.cast_eq_zero_iff (w080701.w702044 p) p] at h
  exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).1 hq.symm h

end w439130.w906888.w735106
