module
public import P.M59593
public import P.M55729

@[expose] public section

namespace w439130.w859866.w451509

namespace w489639

theorem w268921 (r A : ℕ) :
    (1 : ℝ) - 1 / ((2 * (8 * r * (A + 1)) : ℕ) : ℝ) = 1 - w042680 r A / 2 := by
  unfold w042680
  rw [abs_of_nonneg (Nat.cast_nonneg A)]
  push_cast
  rw [div_div, mul_comm (2 : ℝ)]

end w489639

open w489639 in
theorem w902784 : w489639 := by
  intro Cb S hB hS f H k A hsep hr hH hk hF X
  have hL : w573000 (3 * f.natDegree) (1 / 4) A := w439130.w859866.w104631 (by omega) hF
  have w376869 : 8 ≤ 8 * f.natDegree * (A + 1) := by
    have := Nat.mul_le_mul hr (Nat.succ_le_succ (Nat.zero_le A))
    nlinarith
  have w137697 := hS f H k (8 * f.natDegree * (A + 1)) (Cb f.natDegree H A) hsep hr hH hk w376869
    (hB f H A hsep hr hH hL) X
  rw [w268921] at w137697
  exact w137697

end w439130.w859866.w451509
