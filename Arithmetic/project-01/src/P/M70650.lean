import P.M32477
import P.M78914

set_option autoImplicit false
theorem w675311.D.w280751 : w675311.D.w591775 → w675311.D.w992467 := fun _ N m _ _ O I => w675311.D.v191352.v738735 O (w341306.w276638 N m) (fun _ h α a =>
  Finset.mem_finsuppAntidiag.2 ⟨(Finsupp.degree_eq_sum α).symm.trans (by_contra fun q => MvPolynomial.mem_support_iff.1 a (h.coeff_eq_zero q)), Finset.subset_univ _⟩) I
