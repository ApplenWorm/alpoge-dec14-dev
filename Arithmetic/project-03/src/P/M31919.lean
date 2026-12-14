module
public import P.M35475

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606

private theorem w165188 {u : ℝ} (hu : 0 ≤ u) : Real.log (u + 1) ≤ Real.sqrt u := by
  have hs0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have w354342 := Real.sum_le_exp_of_nonneg hs0 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at w354342
  rw [Real.log_le_iff_le_exp (by linarith)]
  nlinarith [mul_nonneg hs0 (sq_nonneg (Real.sqrt u - 3 / 2))]

theorem w480583 : w914129 := by
  intro u a b hu hb h
  have hs0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have h2 : u ≤ a + b * Real.sqrt u := by
    linarith [mul_le_mul_of_nonneg_left (w165188 hu) hb]
  nlinarith [sq_nonneg (b - Real.sqrt u)]

end w439130.v447140.v804606
