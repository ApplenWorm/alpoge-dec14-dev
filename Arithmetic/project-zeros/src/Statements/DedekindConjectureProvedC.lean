import Statements.DedekindConjecture
import P.M72031

set_option autoImplicit false

namespace w257247

theorem w765667 : DedekindConjecture.Quotient := by
  first
  | (intro k K _ _ _ _ _
     obtain ⟨g, hg, h⟩ := w920300.w696083.w715011 k K
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (intro k K _ _ _ _ _
     obtain ⟨g, hg, h⟩ := w920300.w696083.w715011 K k
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | exact w920300.w696083.w715011

end w257247
