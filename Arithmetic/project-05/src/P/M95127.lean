module
public import P.M28414

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial

namespace w804859

theorem w510239 (hP : w417253) (f : ℤ[X]) (k X d : ℕ) (hd : 1 ≤ d) :
    |(ArithmeticFunction.moebius d : ℝ) * w838816 f (d ^ k) X -
        X * ((ArithmeticFunction.moebius d : ℝ) * w576438 f (d ^ k) / (d : ℝ) ^ k)| ≤
      |(ArithmeticFunction.moebius d : ℝ)| * w576438 f (d ^ k) := by
  have h := hP f (d ^ k) X (Nat.one_le_pow _ _ hd)
  push_cast at h
  have e : (ArithmeticFunction.moebius d : ℝ) * w838816 f (d ^ k) X -
        X * ((ArithmeticFunction.moebius d : ℝ) * w576438 f (d ^ k) / (d : ℝ) ^ k) =
      (ArithmeticFunction.moebius d : ℝ) * ((w838816 f (d ^ k) X : ℝ) - X * w576438 f (d ^ k) / (d : ℝ) ^ k) := by
    ring
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem w561530 (d : ℕ) :
    |(ArithmeticFunction.moebius d : ℝ)| = if Squarefree d then 1 else 0 := by
  split_ifs with h
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    simp

end w804859

open w804859 in
theorem w655200 (hP : w417253) : w804859 := by
  intro f k Y X _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ d ∈ Finset.Icc 1 Y, |(ArithmeticFunction.moebius d : ℝ) * w838816 f (d ^ k) X -
          X * ((ArithmeticFunction.moebius d : ℝ) * w576438 f (d ^ k) / (d : ℝ) ^ k)|
      ≤ ∑ d ∈ Finset.Icc 1 Y, |(ArithmeticFunction.moebius d : ℝ)| * w576438 f (d ^ k) :=
        Finset.sum_le_sum fun d hd => w510239 hP f k X d (Finset.mem_Icc.mp hd).1
    _ = ∑ d ∈ Finset.Icc 1 Y with Squarefree d, (w576438 f (d ^ k) : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [w561530]
        split_ifs <;> simp

end w439130.w859866
