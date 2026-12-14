import P.M93984
import P.M46567
import P.M79693

set_option autoImplicit false

theorem w675311.B.w406518.v569334 : w675311.B.w406518.v268372 := by
  intro k L A _ _ _ _ _ _ σ P β j z φ w h1 h2 z0 w579066 h Q w828684
  obtain ⟨s, f, f1, f2⟩ := w675311.w618352.w475112 h1 h2 Q
  exact (mul_eq_zero.1 ((f2 ℂ _ w w579066).trans (h f _ f1 ((f2 L _ z z0).symm.trans (mul_eq_zero_of_left w828684 _))))).resolve_right (pow_ne_zero _ w579066)

theorem w675311.B.w380196 : w675311.B.w639336 → w675311.B.v441415 → w675311.B.w183804 := fun o => w675311.B.w406518.v537254 o.w780749 o.w643805 o.w018069 o.w747954 o.cramer w675311.B.w406518.v569334
