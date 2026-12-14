module
public import P.M30052

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961.w080701
namespace w097391
open w903466 v767560 w904492 v747052.Sub w322504
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w363058 (a : ℕ → ℝ) (q : ℕ) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), a j = ∑ j ∈ Finset.range q, (q - j : ℝ) * a j := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : ∀ j : ℕ, (((q + 1 : ℕ) : ℝ) - j) * a j = (q - j) * a j + a j := fun j => by push_cast; ring
    simp_rw [Finset.sum_range_succ (fun d => ∑ j ∈ Finset.range (d + 1), a j), ih, e, Finset.sum_add_distrib,
      Finset.sum_range_succ (fun j => ((q : ℝ) - j) * a j), sub_self, zero_mul, add_zero]

theorem w777085 (s : ℕ) : ∑ j ∈ Finset.range s, (j : ℝ) = s * (s - 1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem w431374 {x : M.F} {R : ℕ} (h : w327685 x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ :=
  top_le_iff.1 (h.2.1 ▸ x.anti ha)

theorem w691524 {x : M.F} {c : ℕ} (h : w327685 x c) :
    ∑ j ∈ Finset.range (2 * c), (M.v296260 - w553964 (x.step (c - j))) = w418327 x c := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← h.w499633]
  delta w418327; push_cast; ring

theorem w341255 {x : M.F} {c : ℕ} (h : w327685 x c) :
    ∑ j ∈ Finset.range (2 * c), (j : ℝ) * (M.v296260 - w553964 (x.step (c - j))) = w287016 x c := by
  have h2 := h.w803044
  have h4 : ∑ i ∈ Finset.range (2 * c), (2 * (c - i : ℝ) - 1) * w553964 (x.step (c - i)) =
      (2 * c - 1) * ∑ i ∈ Finset.range (2 * c), w553964 (x.step (c - i)) -
        2 * ∑ i ∈ Finset.range (2 * c), (i : ℝ) * w553964 (x.step (c - i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h4] at h2
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w777085]
  delta w287016; push_cast at *
  linear_combination (-1 / 2 : ℝ) * h2 + ((2 * c - 1) / 2 : ℝ) * h.w499633

theorem w683273 {x : M.F} {c : ℕ} (h : w327685 x c) {q : ℕ} (hq : 2 * c ≤ q) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), (M.v296260 - w553964 (x.step (c - j))) =
      q * w418327 x c - w287016 x c := by
  have hz : ∀ j ∈ Finset.Ico (2 * c) q, ((q : ℝ) - j) * (M.v296260 - w553964 (x.step (c - j))) = 0 := by
    intro j hj
    have : (2 * c : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.1 hj).1
    rw [w431374 h (by linarith)]
    simp only [w322504.v296260, sub_self, mul_zero]
  rw [w363058, ← Finset.sum_range_add_sum_Ico _ hq, Finset.sum_eq_zero hz, add_zero]
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, w691524 h, w341255 h]

end w097391
end w357961.w080701
