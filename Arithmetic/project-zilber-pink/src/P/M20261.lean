import Mathlib
import P.M33870
import P.M62015


namespace v648205
namespace Core

open Complex

private lemma w056220 (c : ℕ → ℂ) (d : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ d * ArithmeticFunction.vonMangoldt n) : 0 ≤ d := by
  have h2 := hc 2
  rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two] at h2
  have hl : (0 : ℝ) < Real.log ((2 : ℕ) : ℝ) := by
    have : (1 : ℝ) < ((2 : ℕ) : ℝ) := by norm_num
    exact Real.log_pos this
  by_contra hd
  push Not at hd
  have : d * Real.log ((2 : ℕ) : ℝ) < 0 := mul_neg_of_neg_of_pos hd hl
  linarith [norm_nonneg (c 2)]

private lemma w387638 (x : ℝ) (hx : 3 ≤ x) :
    Real.log (x + 1) / (x + 1) ^ 2 ≤ (1 + Real.log x) / x - (1 + Real.log (x + 1)) / (x + 1) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have hL : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) he
  have hmono : Real.log x ≤ Real.log (x + 1) := Real.log_le_log hx0 (by linarith)
  have hdiff : Real.log (x + 1) - Real.log x ≤ 1 / x := by
    have hq : 0 < (x + 1) / x := div_pos hx1 hx0
    have h := Real.log_le_sub_one_of_pos hq
    rw [Real.log_div hx1.ne' hx0.ne'] at h
    have : (x + 1) / x - 1 = 1 / x := by field_simp; ring
    linarith
  set L := Real.log x with w842274
  set L' := Real.log (x + 1) with w771755
  set δ := x * (L' - L) with hδ
  have w522544 : 0 ≤ δ := mul_nonneg hx0.le (by linarith)
  have hδ1 : δ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hdiff hx0.le
    rw [mul_one_div_cancel hx0.ne'] at this
    exact this
  have key : (1 + L) / x - (1 + L') / (x + 1) - L' / (x + 1) ^ 2
      = (x + 1 + L - (x + 2) * δ) / (x * (x + 1) ^ 2) := by
    rw [hδ]
    field_simp
    ring
  have hnum : 0 ≤ x + 1 + L - (x + 2) * δ := by nlinarith
  have : 0 ≤ (1 + L) / x - (1 + L') / (x + 1) - L' / (x + 1) ^ 2 := by
    rw [key]; positivity
  linarith

private lemma w797039 (m : ℕ) :
    ∑ i ∈ Finset.range (m + 4), Real.log (i : ℝ) / (i : ℝ) ^ 2
      ≤ Real.log 2 / 4 + Real.log 3 / 9 + (1 + Real.log 3) / 3
        - (1 + Real.log ((m : ℝ) + 3)) / ((m : ℝ) + 3) := by
  induction m with
  | zero =>
    norm_num [Finset.sum_range_succ]
  | succ k ih =>
    have w424931 := w387638 ((k : ℝ) + 3) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    rw [show k + 1 + 4 = k + 4 + 1 by ring, Finset.sum_range_succ]
    have e1 : (((k + 4 : ℕ) : ℝ)) = (k : ℝ) + 3 + 1 := by push_cast; ring
    have e2 : ((k + 1 : ℕ) : ℝ) + 3 = (k : ℝ) + 3 + 1 := by push_cast; ring
    rw [e1, e2]
    linarith

private lemma w203659 (N : ℕ) :
    ∑ i ∈ Finset.range N, ArithmeticFunction.vonMangoldt i / (i : ℝ) ^ 2 ≤ 1.1 := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have w317100 : Real.log 3 ≤ Real.log 2 + 1 / 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    have hm : Real.log (2 * (3 / 2 : ℝ)) = Real.log 2 + Real.log (3 / 2) :=
      Real.log_mul (by norm_num) (by norm_num)
    rw [show (2 : ℝ) * (3 / 2) = 3 by norm_num] at hm
    linarith
  have hF : 0 ≤ (1 + Real.log ((N : ℝ) + 3)) / ((N : ℝ) + 3) := by
    have : 0 ≤ Real.log ((N : ℝ) + 3) := Real.log_nonneg (by linarith)
    exact div_nonneg (by linarith) (by linarith)
  calc ∑ i ∈ Finset.range N, ArithmeticFunction.vonMangoldt i / (i : ℝ) ^ 2
      ≤ ∑ i ∈ Finset.range N, Real.log (i : ℝ) / (i : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        gcongr
        exact ArithmeticFunction.vonMangoldt_le_log
    _ ≤ ∑ i ∈ Finset.range (N + 4), Real.log (i : ℝ) / (i : ℝ) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          simp only [Finset.mem_range] at hi ⊢
          omega
        · intro i _ _
          exact div_nonneg (Real.log_natCast_nonneg i) (by positivity)
    _ ≤ Real.log 2 / 4 + Real.log 3 / 9 + (1 + Real.log 3) / 3
        - (1 + Real.log ((N : ℝ) + 3)) / ((N : ℝ) + 3) := w797039 N
    _ ≤ 1.1 := by linarith [Real.log_two_lt_d9]

private lemma w079620 (n : ℕ) :
    0 ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)

theorem w318256 (c : ℕ → ℂ) (d : ℝ) (hc : ∀ n : ℕ, ‖c n‖ ≤ d * ArithmeticFunction.vonMangoldt n)
    (s : ℂ) (hs : 2 ≤ s.re) : ‖LSeries c s‖ ≤ 1.1 * d := by
  have hd := w056220 c d hc
  set g : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 with hg
  have w043565 : Summable g :=
    summable_of_sum_range_le w079620 w203659
  have w053551 : ∑' n, g n ≤ 1.1 :=
    Real.tsum_le_of_sum_range_le w079620 w203659
  have hbound : ∀ n, ‖LSeries.term c s n‖ ≤ d * g n := by
    intro n
    rw [LSeries.norm_term_eq]
    split_ifs with hn
    · exact mul_nonneg hd (w079620 n)
    · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)
      have hpos : (0 : ℝ) < (n : ℝ) ^ (2 : ℝ) := by positivity
      have w462571 : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le hn1 hs
      have hnum : 0 ≤ d * ArithmeticFunction.vonMangoldt n :=
        mul_nonneg hd ArithmeticFunction.vonMangoldt_nonneg
      calc ‖c n‖ / (n : ℝ) ^ s.re ≤ d * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
            gcongr
            exact hc n
        _ ≤ d * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (2 : ℝ) :=
            div_le_div_of_nonneg_left hnum hpos w462571
        _ = d * g n := by rw [Real.rpow_two, hg, mul_div_assoc]
  calc ‖LSeries c s‖ ≤ d * ∑' n, g n :=
        tsum_of_norm_bounded (w043565.hasSum.mul_left d) hbound
    _ ≤ d * 1.1 := mul_le_mul_of_nonneg_left w053551 hd
    _ = 1.1 * d := mul_comm _ _

theorem w204678 (c : ℕ → ℂ) (d : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ d * ArithmeticFunction.vonMangoldt n) (s : ℂ) (hs : 1 < s.re) :
    LSeriesSummable c s := by
  have hd := w056220 c d hc
  have hΛ := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  refine Summable.of_norm_bounded (hΛ.norm.mul_left d) fun n => ?_
  simp only [LSeries.norm_term_eq]
  split_ifs with hn
  · simp
  · have hnorm : ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ = ArithmeticFunction.vonMangoldt n := by
      rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rw [hnorm, ← mul_div_assoc]
    gcongr
    exact hc n

end Core
end v648205
