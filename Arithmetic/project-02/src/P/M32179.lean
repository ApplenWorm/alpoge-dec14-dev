module
public import P.M21334

@[expose] public section

noncomputable section
namespace w439130.w000119.v692232
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w987830 : w611856 := by
  intro p _ m a
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [v957260, w269440, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [w548559.w765952, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, Nat.cast_mul, Nat.cast_pow, pow_succ]
  field_simp

end w439130.w000119.v692232
