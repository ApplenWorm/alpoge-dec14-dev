import Mathlib
import P.M33870
import P.M62015

namespace v648205
namespace w122608

open Complex

theorem w960334 (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) (y h : ℝ) (hy : 0 ≤ y) (hh : 0 < h) :
    h * ∑ n ∈ Finset.Iic ⌊y⌋₊, b n ≤
      ∑ n ∈ Finset.Iic ⌊y + h⌋₊, b n * (y + h - n) - ∑ n ∈ Finset.Iic ⌊y⌋₊, b n * (y - n) := by
  have hyh : 0 ≤ y + h := by linarith
  have hsub : Finset.Iic ⌊y⌋₊ ⊆ Finset.Iic ⌊y + h⌋₊ :=
    Finset.Iic_subset_Iic.mpr (Nat.floor_mono (by linarith))
  have e1 : ∑ n ∈ Finset.Iic ⌊y + h⌋₊ \ Finset.Iic ⌊y⌋₊, b n * (y + h - n) +
      ∑ n ∈ Finset.Iic ⌊y⌋₊, b n * (y + h - n) =
      ∑ n ∈ Finset.Iic ⌊y + h⌋₊, b n * (y + h - n) := Finset.sum_sdiff hsub
  have h1 : 0 ≤ ∑ n ∈ Finset.Iic ⌊y + h⌋₊ \ Finset.Iic ⌊y⌋₊, b n * (y + h - n) := by
    refine Finset.sum_nonneg (fun n hn => mul_nonneg (hb n) ?_)
    have hn' := (Finset.mem_sdiff.mp hn).1
    rw [Finset.mem_Iic] at hn'
    have c1 : (n : ℝ) ≤ (⌊y + h⌋₊ : ℝ) := Nat.cast_le.mpr hn'
    have c2 : (⌊y + h⌋₊ : ℝ) ≤ y + h := Nat.floor_le hyh
    linarith
  have h2 : ∑ n ∈ Finset.Iic ⌊y⌋₊, b n * (y + h - n) - ∑ n ∈ Finset.Iic ⌊y⌋₊, b n * (y - n) =
      h * ∑ n ∈ Finset.Iic ⌊y⌋₊, b n := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    ring
  linarith

theorem w656839 (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) (y h : ℝ) (hh : 0 < h) (hyh : h ≤ y) :
    ∑ n ∈ Finset.Iic ⌊y⌋₊, b n * (y - n) - ∑ n ∈ Finset.Iic ⌊y - h⌋₊, b n * (y - h - n) ≤
      h * ∑ n ∈ Finset.Iic ⌊y⌋₊, b n := by
  have hsub : Finset.Iic ⌊y - h⌋₊ ⊆ Finset.Iic ⌊y⌋₊ :=
    Finset.Iic_subset_Iic.mpr (Nat.floor_mono (by linarith))
  have e1 : ∑ n ∈ Finset.Iic ⌊y⌋₊ \ Finset.Iic ⌊y - h⌋₊, b n * (y - n) +
      ∑ n ∈ Finset.Iic ⌊y - h⌋₊, b n * (y - n) =
      ∑ n ∈ Finset.Iic ⌊y⌋₊, b n * (y - n) := Finset.sum_sdiff hsub
  have e2 : ∑ n ∈ Finset.Iic ⌊y⌋₊ \ Finset.Iic ⌊y - h⌋₊, b n +
      ∑ n ∈ Finset.Iic ⌊y - h⌋₊, b n =
      ∑ n ∈ Finset.Iic ⌊y⌋₊, b n := Finset.sum_sdiff hsub
  have h3 : ∑ n ∈ Finset.Iic ⌊y⌋₊ \ Finset.Iic ⌊y - h⌋₊, b n * (y - n) ≤
      h * ∑ n ∈ Finset.Iic ⌊y⌋₊ \ Finset.Iic ⌊y - h⌋₊, b n := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun n hn => ?_)
    have hn' := (Finset.mem_sdiff.mp hn).2
    rw [Finset.mem_Iic, not_le] at hn'
    have c1 : y - h < (n : ℝ) := Nat.lt_of_floor_lt hn'
    have c2 : b n * (y - n) ≤ b n * h := mul_le_mul_of_nonneg_left (by linarith) (hb n)
    linarith [mul_comm (b n) h]
  have h4 : ∑ n ∈ Finset.Iic ⌊y - h⌋₊, b n * (y - n) -
      ∑ n ∈ Finset.Iic ⌊y - h⌋₊, b n * (y - h - n) = h * ∑ n ∈ Finset.Iic ⌊y - h⌋₊, b n := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    ring
  rw [← e2, mul_add]
  linarith

end w122608
end v648205
