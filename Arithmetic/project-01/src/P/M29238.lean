import P.M12966

noncomputable section
namespace w439130.w078010
open w357961.w560388.w846893

namespace w239954

private theorem w010993 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : v174850 dep) :
    ∑ l, w731930 p b l = Finsupp.weight (fun v : v973332 dep => p ^ v.1.2) b := by
  simp only [w731930, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

end w239954

open w239954 in
theorem w867735 : w239954 := by
  intro p hp m ι _ _ I
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [w010993]
  simp only [v957260, w269440, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

end w439130.w078010
