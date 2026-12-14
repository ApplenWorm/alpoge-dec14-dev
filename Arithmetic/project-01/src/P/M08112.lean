import Mathlib

open Polynomial Finset

namespace w439130.w772194.w438592.w829726.w152171

def w622273 (p : Polynomial ℂ) (d j : ℕ) (r : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (d + 1), if j < k then p.coeff k * r ^ (k - 1 - j) else 0

private theorem w747970 (p : Polynomial ℂ) (d : ℕ) (r s : ℂ) :
    ∑ j ∈ Finset.range d, w622273 p d j r * s ^ j =
      ∑ k ∈ Finset.range (d + 1), p.coeff k * ∑ j ∈ Finset.range k, s ^ j * r ^ (k - 1 - j) := by
  simp only [w622273, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have w453312 : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have w780468 : (Finset.range d).filter (fun j => j < k) = Finset.range k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter, w780468]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem w156288 {p : Polynomial ℂ} {d : ℕ} (hp : p.natDegree ≤ d) (r s : ℂ) :
    (s - r) * ∑ j ∈ Finset.range d, w622273 p d j r * s ^ j = p.eval s - p.eval r := by
  rw [w747970, Finset.mul_sum, eval_eq_sum_range' (Nat.lt_succ_of_le hp) s,
    eval_eq_sum_range' (Nat.lt_succ_of_le hp) r, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul]
  ring

theorem w112532 {p : Polynomial ℂ} {d : ℕ} (hp : p.natDegree ≤ d) (r : ℂ) :
    ∑ j ∈ Finset.range d, w622273 p d j r * r ^ j = p.derivative.eval r := by
  rw [w747970, derivative_eval,
    sum_over_range' p (fun n => by simp) (d + 1) (Nat.lt_succ_of_le hp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have w220495 : ∀ j ∈ Finset.range k, r ^ j * r ^ (k - 1 - j) = r ^ (k - 1) := by
    intro j hj
    rw [← pow_add]
    congr 1
    have := Finset.mem_range.mp hj
    omega
  rw [Finset.sum_congr rfl w220495, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem w848569 {p : Polynomial ℂ} {d : ℕ} (hp : p.natDegree ≤ d) (w713276 : p ≠ 0) (v : ℂ → ℂ)
    {s : ℂ} (hs : p.IsRoot s) :
    ∑ j ∈ Finset.range d, (∑ r ∈ p.roots.toFinset, v r * w622273 p d j r) * s ^ j =
      v s * p.derivative.eval s := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum]
  have w866345 : s ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots w713276).mpr hs)
  rw [Finset.sum_eq_single_of_mem s w866345, w112532 hp]
  intro r hr hrs
  have w432456 : p.IsRoot r := (mem_roots w713276).mp (Multiset.mem_toFinset.mp hr)
  have w579418 := w156288 hp r s
  rw [hs.eq_zero, w432456.eq_zero, sub_zero] at w579418
  rw [(mul_eq_zero.mp w579418).resolve_left (sub_ne_zero.mpr (Ne.symm hrs)), mul_zero]

end w439130.w772194.w438592.w829726.w152171
