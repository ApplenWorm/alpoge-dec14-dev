module
public import P.M12160

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.v074912
open MvPolynomial

namespace w377930

variable {ι : Type} [DecidableEq ι]

theorem w734631 (T : Finset ι) (a : ℤ) : w247467 T (C a) = C (C a) := by
  simp [w247467]

theorem w743170 (T : Finset ι) (p q : MvPolynomial (Option ι) ℤ) :
    w247467 T (p + q) = w247467 T p + w247467 T q := by
  simp [w247467]

theorem w778514 (T : Finset ι) (p q : MvPolynomial (Option ι) ℤ) :
    w247467 T (p * q) = w247467 T p * w247467 T q := by
  simp [w247467]

end w377930

open w377930 in
theorem w279220 : w377930 := by
  intro ι _ T ρ h W
  induction W using MvPolynomial.induction_on with
  | C a => rw [w734631]; simp
  | add p q hp hq => simp only [w743170, map_add, hp, hq]
  | mul_X p n hp =>
    rw [w778514, map_mul, map_mul, hp, map_mul]
    congr 1
    rcases n with _ | i
    · simp [w247467, w764712]
    · by_cases hi : i ∈ T
      · simp [w247467, w764712, hi]
      · simp [w247467, w764712, hi]

end w439130.v262029.w374723.v074912
