module

public import P.M41261

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v625783
open Polynomial

namespace w086557

variable {L : Type} [Field L]

theorem w300202 {c y : PowerSeries L} {m : ℕ} (hc : PowerSeries.coeff 0 c ≠ 0) (hy : y.order = m)
    (e : ℕ) : (c * y ^ e).order = ((e * m : ℕ) : ℕ∞) := by
  have hc0 : c.order = 0 := by
    simpa using (PowerSeries.order_eq_nat (φ := c) (n := 0)).2 ⟨hc, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [PowerSeries.order_mul, PowerSeries.order_pow, hc0, hy, zero_add, nsmul_eq_mul]
  push_cast
  rfl

end w086557

open w086557 in
theorem w602157 : w086557 := by
  intro L _ P y hP hunit w432456 hy
  by_contra h0
  set m := y.order.toNat
  have w895458 : y.order = m := (ENat.natCast_toNat (by rwa [Ne, PowerSeries.order_eq_top])).symm
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      have : y.order = ((0 : ℕ) : ℕ∞) := by rw [w895458, h]
      exact ((PowerSeries.order_eq_nat.1 this).1) h0
    · exact h
  have hP0 : P ≠ 0 := hP.ne_zero
  set k₀ := P.natTrailingDegree
  have w454381 : ∀ k ∈ P.support, PowerSeries.coeff 0 (P.coeff k) ≠ 0 := fun k hk h =>
    (mem_support_iff.1 hk) (hunit k h)
  have key : PowerSeries.coeff (k₀ * m) (P.eval y) ≠ 0 := by
    rw [eval_eq_sum, Polynomial.sum_def, map_sum,
      Finset.sum_eq_single_of_mem k₀ (natTrailingDegree_mem_support_of_nonzero hP0)]
    · have := w300202 (w454381 k₀ (natTrailingDegree_mem_support_of_nonzero hP0)) w895458 k₀
      exact (PowerSeries.order_eq_nat.1 this).1
    · intro k hk w713276
      have hlt : k₀ < k := lt_of_le_of_ne (natTrailingDegree_le_of_mem_supp k hk) (Ne.symm w713276)
      apply PowerSeries.coeff_of_lt_order
      rw [w300202 (w454381 k hk) w895458 k]
      exact_mod_cast Nat.mul_lt_mul_of_pos_right hlt hm1
  rw [w432456, map_zero] at key
  exact key rfl

end w439130.v262029.w988133.v625783
