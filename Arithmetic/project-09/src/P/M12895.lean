import P.M68923
import P.M30010

noncomputable section

namespace w439130.v861911.w063824

open MvPolynomial

theorem w707671 : w319688 := by
  intro F τ _ Λ s z q y b a
  classical
  unfold w563317
  convert w408040.w064542.w823845 (s.homogeneous (a, b)) _ ?_
  rintro (l | l)
  · exact isHomogeneous_C _ _
  · simp only [Sum.elim_inr]
    rw [← zero_add 1]
    refine IsHomogeneous.mul ?_ (IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X _ _)
    split_ifs
    · exact isHomogeneous_C _ _
    · simpa using isHomogeneous_one (Fin q) F

end w439130.v861911.w063824
