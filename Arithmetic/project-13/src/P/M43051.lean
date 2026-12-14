import P.M44652

section

open scoped BigOperators
noncomputable section
namespace w439130
namespace w761738
open w357961 MvPolynomial NumberField

section House
variable {F : Type} [Field F] [NumberField F]

theorem v387158 (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem w201631 (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _

theorem v648556 {α : Type} (s : Finset α) (f : α → F) : house (∑ a ∈ s, f a) ≤ ∑ a ∈ s,
    house (f a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _

theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp

theorem w313712 : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this

theorem w462571 (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using w313712
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (v387158 _ _).trans (mul_le_mul_of_nonneg_right ih (w201631 _))

end House

end w761738

end w439130
