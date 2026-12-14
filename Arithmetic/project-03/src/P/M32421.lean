module
public import P.M25128

@[expose] public section

namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w909654 : w684316 := by
  intro p _ n r F x y A
  rw [w859392, ev, ev]
  refine (MvPolynomial.aeval_rename _ _ _).trans ?_
  congr 2
  funext v
  simp only [Function.comp_apply, w664217]
  have h : w551180 r F x y (w173391 (r ^ 2 + 1) v.1.1) = ![x, y] v.1.1 := by
    obtain ⟨⟨i, j⟩, w573381⟩ := v
    fin_cases i <;> rfl
  exact congrArg (fun t : ℤ => (t : WittVector p (w080701.w702044 p)).coeff v.1.2) h

end w439130.v447140
