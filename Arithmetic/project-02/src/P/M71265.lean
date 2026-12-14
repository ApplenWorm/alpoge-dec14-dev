import P.M15797

open Finset

namespace w439130.w705092.w541206.v228379.w001075

private theorem w767945 (x : ℕ) : (x + 2) ^ 2 ≤ ex x :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem w603719 (x : ℕ) : x ≤ ex x :=
  le_trans (by nlinarith) (w767945 x)

private theorem w611142 (n x : ℕ) : x ≤ ex^[n] x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (w603719 x).trans (ih _)

private theorem w317898 (s : ℕ) : s ^ 2 + 8 * s + 7 ≤ ex^[6] s := by
  have h2 : ex (ex s) ≤ ex^[6] s := by
    rw [show 6 = 4 + 2 from rfl, Function.iterate_add_apply]
    exact w611142 4 _
  have h1 := w767945 s
  have h3 := w767945 (ex s)
  nlinarith

private theorem w230112 (s a : ℕ) (ha : a ≤ s) :
    32 * a ^ 2 * (2 ^ s) ^ 2 * 2 ^ (s * (s + 1)) * 2 ^ s ≤ 2 ^ (s ^ 2 + 6 * s + 5) := by
  have hs : s < 2 ^ s := Nat.lt_two_pow_self
  have w158765 : a ^ 2 ≤ 2 ^ (2 * s) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left (ha.trans hs.le) 2
  calc 32 * a ^ 2 * (2 ^ s) ^ 2 * 2 ^ (s * (s + 1)) * 2 ^ s
      ≤ 2 ^ 5 * 2 ^ (2 * s) * 2 ^ (2 * s) * 2 ^ (s * (s + 1)) * 2 ^ s := by
        have h4 : ((2 : ℕ) ^ s) ^ 2 = 2 ^ (2 * s) := by rw [← pow_mul, mul_comm]
        rw [h4]
        gcongr
        norm_num
    _ = 2 ^ (s ^ 2 + 6 * s + 5) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
        congr 1
        ring

private theorem w108884 (s a p : ℕ) (ha : a ≤ s) :
    ∑ q ∈ range (p + 1), 2 ^ (s * (q + 1)) * 2 ^ (q + s) *
      (32 * a ^ 2 * (2 ^ s) ^ 2 * 2 ^ (s * (s + 1)) * 2 ^ s) ^ (p - q) ≤ 2 ^ (ex^[6] s * (p + 1)) := by
  set D := s ^ 2 + 6 * s + 5
  set c := s ^ 2 + 8 * s + 6
  have w220495 : ∀ q ∈ range (p + 1), 2 ^ (s * (q + 1)) * 2 ^ (q + s) *
      (32 * a ^ 2 * (2 ^ s) ^ 2 * 2 ^ (s * (s + 1)) * 2 ^ s) ^ (p - q) ≤ 2 ^ (c * (p + 1)) := by
    intro q hq
    have hqp : q ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hq)
    calc 2 ^ (s * (q + 1)) * 2 ^ (q + s) * (32 * a ^ 2 * (2 ^ s) ^ 2 * 2 ^ (s * (s + 1)) * 2 ^ s) ^ (p - q)
        ≤ 2 ^ (s * (q + 1)) * 2 ^ (q + s) * (2 ^ D) ^ (p - q) := by
          gcongr
          exact w230112 s a ha
      _ = 2 ^ (s * (q + 1) + (q + s) + D * (p - q)) := by
          rw [← pow_mul, ← pow_add, ← pow_add]
      _ ≤ 2 ^ (c * (p + 1)) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have h1 : s * (q + 1) ≤ s * (p + 1) := Nat.mul_le_mul_left _ (by omega)
          have h2 : D * (p - q) ≤ D * p := Nat.mul_le_mul_left _ (by omega)
          have h3 : c * (p + 1) = s * (p + 1) + (p + s) + D * p + (s ^ 2 + s * p + 6 * s + 6) := by
            simp only [c, D]; ring
          rw [h3]
          exact (Nat.add_le_add (Nat.add_le_add h1 (by omega)) h2).trans (Nat.le_add_right _ _)
  calc ∑ q ∈ range (p + 1), 2 ^ (s * (q + 1)) * 2 ^ (q + s) *
        (32 * a ^ 2 * (2 ^ s) ^ 2 * 2 ^ (s * (s + 1)) * 2 ^ s) ^ (p - q)
      ≤ ∑ _q ∈ range (p + 1), 2 ^ (c * (p + 1)) := sum_le_sum w220495
    _ = (p + 1) * 2 ^ (c * (p + 1)) := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ 2 ^ (p + 1) * 2 ^ (c * (p + 1)) := by
        gcongr
        exact (Nat.lt_two_pow_self).le
    _ = 2 ^ ((c + 1) * (p + 1)) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ (ex^[6] s * (p + 1)) := by
        refine Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ ?_)
        exact w317898 s

theorem w690634 (s a p : ℕ) (ha : a ≤ s) :
    ∑ q ∈ range (p + 1), (2 : ℝ) ^ (s * (q + 1)) * 2 ^ (q + s) *
      (32 * a ^ 2 * ((2 : ℝ) ^ s) ^ 2 * 2 ^ (s * (s + 1)) * 2 ^ s) ^ (p - q) ≤ 2 ^ (ex^[6] s * (p + 1)) := by
  exact_mod_cast w108884 s a p ha

end w439130.w705092.w541206.v228379.w001075
