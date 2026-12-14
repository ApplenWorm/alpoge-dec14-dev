module
public import P.M01450

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial

namespace w674306

theorem w985553 (f : ℤ[X]) (s : ℤ) : (f.comp (X + C s)).natDegree = f.natDegree := by
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

theorem w691635 {f : ℤ[X]} (hf : f ≠ 0) (s : ℤ) : f.comp (X + C s) ≠ 0 := by
  intro h
  have hl := leadingCoeff_comp (p := f) (q := X + C s) (by rw [natDegree_X_add_C]; exact one_ne_zero)
  rw [h, leadingCoeff_zero, leadingCoeff_X_add_C, one_pow, mul_one] at hl
  exact hf (leadingCoeff_eq_zero.mp hl.symm)

end w674306

open w674306 in
theorem w203251 : w674306 := by
  intro f S
  unfold w503104
  by_cases hf : f = 0
  · subst hf
    simp only [zero_comp, Finset.prod_const, natDegree_zero, mul_zero]
    exact Nat.le_zero.mp ((natDegree_pow_le).trans (by simp))
  · rw [natDegree_prod _ _ (fun s _ => w691635 hf s)]
    simp only [w985553, Finset.sum_const, smul_eq_mul]

end w439130.w859866
