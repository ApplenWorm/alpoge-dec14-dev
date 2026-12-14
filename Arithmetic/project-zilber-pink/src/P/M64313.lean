import Mathlib
import P.M33870
import P.M62015
import P.M67446
import P.M40338
import P.M59573

namespace v648205
namespace Core
namespace v359570

open Complex Filter Topology MeasureTheory

private lemma w136316 (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    field_simp
    ring

private lemma w679779 (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ 1 := by
  rw [w136316]
  have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith

private lemma w739758 (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun k : ℕ => x / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ∧
      ∑' k : ℕ, x / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ x := by
  have hnn : ∀ k : ℕ, 0 ≤ x / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := fun k => by positivity
  have w998640 : ∀ n : ℕ, ∑ k ∈ Finset.range n, x / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ x := by
    intro n
    have h := w679779 n
    have : ∑ k ∈ Finset.range n, x / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
        x * ∑ k ∈ Finset.range n, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [this]
    nlinarith
  exact ⟨summable_of_sum_range_le hnn w998640, Real.tsum_le_of_sum_range_le hnn w998640⟩

private lemma w761509 (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) (k : ℕ) :
    ‖w262424 x (-(2 * (((k + 1 : ℕ)) : ℂ) + r))‖ ≤ x / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  set t : ℝ := 2 * ((k : ℝ) + 1) + r with w467053
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr1 : (r : ℝ) ≤ 1 := by exact_mod_cast hr
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ht : 2 ≤ t := by rw [w467053]; linarith
  have hs : (-(2 * (((k + 1 : ℕ)) : ℂ) + r)) = -((t : ℝ) : ℂ) := by
    rw [w467053]; push_cast; ring
  rw [hs]
  have h0 : -((t : ℝ) : ℂ) ≠ 0 := by
    rw [neg_ne_zero, Complex.ofReal_ne_zero]; linarith
  have h1 : -((t : ℝ) : ℂ) ≠ -1 := by
    intro h
    have h' : ((t : ℝ) : ℂ) = 1 := neg_inj.mp h
    rw [Complex.ofReal_eq_one] at h'
    linarith
  rw [w348371 x hx _ h0 h1]
  have he : -((t : ℝ) : ℂ) + 1 = ((1 - t : ℝ) : ℂ) := by push_cast; ring
  have w957186 : (2 : ℂ) ^ (((1 - t : ℝ)) : ℂ) = (((2 : ℝ) ^ (1 - t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hxc : (x : ℂ) ^ (((1 - t : ℝ)) : ℂ) = ((x ^ (1 - t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by linarith : (0 : ℝ) ≤ x)]
  rw [he, w957186, hxc]
  set a : ℝ := (2 : ℝ) ^ (1 - t) with w112074
  set b : ℝ := x ^ (1 - t) with w749989
  have w688553 : (((x : ℂ) - 2) - ((x : ℂ) - 1) * (a : ℂ) + (b : ℂ)) / (-((t : ℝ) : ℂ) * ((1 - t : ℝ) : ℂ))
      = ((((x - 2) - (x - 1) * a + b) / (t * (t - 1)) : ℝ) : ℂ) := by
    push_cast
    have htc : ((t : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; linarith
    have w149311 : ((t : ℝ) : ℂ) - 1 ≠ 0 := by
      intro h
      have : ((t : ℝ) : ℂ) = 1 := by linear_combination h
      rw [Complex.ofReal_eq_one] at this
      linarith
    have w443970 : (1 : ℂ) - ((t : ℝ) : ℂ) ≠ 0 := by
      intro h; exact w149311 (by linear_combination -h)
    field_simp
    ring
  rw [w688553, Complex.norm_real, Real.norm_eq_abs]
  have ha0 : 0 ≤ a := by rw [w112074]; positivity
  have w055743 : 0 ≤ b := by rw [w749989]; exact Real.rpow_nonneg (by linarith) _
  have w350689 : a ≤ 1 := by
    rw [w112074]; exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hb1 : b ≤ 1 := by
    rw [w749989]; exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hD : 0 < t * (t - 1) := by nlinarith
  have hE : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
  have w193190 : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ t * (t - 1) := by rw [w467053]; nlinarith
  have hN : |(x - 2) - (x - 1) * a + b| ≤ x := by
    rw [abs_le]; constructor <;> nlinarith
  rw [abs_div, abs_of_pos hD]
  exact div_le_div₀ (by linarith) hN hE w193190

private lemma w263796 (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    Summable (fun k : ℕ => ‖w262424 x (-(2 * (((k + 1 : ℕ)) : ℂ) + r))‖) ∧
      ∑' k : ℕ, ‖w262424 x (-(2 * (((k + 1 : ℕ)) : ℂ) + r))‖ ≤ x := by
  obtain ⟨hs, hle⟩ := w739758 x (by linarith)
  have hs' : Summable (fun k : ℕ => ‖w262424 x (-(2 * (((k + 1 : ℕ)) : ℂ) + r))‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) (w761509 x hx r hr) hs
  refine ⟨hs', le_trans ?_ hle⟩
  exact Summable.tsum_le_tsum (w761509 x hx r hr) hs' hs

theorem w978899 (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    Summable (fun k : ℕ => ‖w262424 x (-(2 * (k : ℂ) + r))‖) := by
  have h := (w263796 x hx r hr).1
  exact (summable_nat_add_iff 1).mp h

theorem w863708 (x : ℝ) (hx : 2 ≤ x) :
    ‖∑' k : ℕ, w262424 x (-(2 * (k : ℂ)))‖ ≤ x * Real.log x + 2 * x := by
  have w800729 := w263796 x hx 0 (by norm_num)
  simp only [Nat.cast_zero, add_zero] at w800729
  have hS : Summable (fun k : ℕ => w262424 x (-(2 * (k : ℂ)))) := by
    have h := w978899 x hx 0 (by norm_num)
    simp only [Nat.cast_zero, add_zero] at h
    exact h.of_norm
  rw [hS.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, neg_zero]
  have h0 : ‖w262424 x 0‖ ≤ x * Real.log x := by
    rw [w746232 x hx, Complex.norm_real, Real.norm_eq_abs, abs_le]
    obtain ⟨a, b, _, _⟩ := w904804 x hx
    constructor <;> nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)]
  have h1 : ‖∑' k : ℕ, w262424 x (-(2 * (((k + 1 : ℕ)) : ℂ)))‖ ≤ x :=
    (norm_tsum_le_tsum_norm w800729.1).trans w800729.2
  refine (norm_add_le _ _).trans ((add_le_add h0 h1).trans ?_)
  linarith

theorem w987538 (x : ℝ) (hx : 2 ≤ x) :
    ‖∑' k : ℕ, w262424 x (-(2 * (k : ℂ) + 1))‖ ≤ 2 * x := by
  have w800729 := w263796 x hx 1 le_rfl
  simp only [Nat.cast_one] at w800729
  have hS : Summable (fun k : ℕ => w262424 x (-(2 * (k : ℂ) + 1))) := by
    have h := w978899 x hx 1 le_rfl
    simp only [Nat.cast_one] at h
    exact h.of_norm
  rw [hS.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_add]
  have h0 : ‖w262424 x (-1)‖ ≤ x := by
    rw [w446939 x hx, Complex.norm_real, Real.norm_eq_abs, abs_le]
    obtain ⟨_, _, a, b⟩ := w904804 x hx
    constructor <;> linarith
  have h1 : ‖∑' k : ℕ, w262424 x (-(2 * (((k + 1 : ℕ)) : ℂ) + 1))‖ ≤ x :=
    (norm_tsum_le_tsum_norm w800729.1).trans w800729.2
  refine (norm_add_le _ _).trans ((add_le_add h0 h1).trans ?_)
  linarith

end v359570
end Core
end v648205
