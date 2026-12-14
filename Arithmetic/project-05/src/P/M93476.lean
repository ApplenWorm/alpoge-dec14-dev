module
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Polynomial.CauchyBound

@[expose] public section

noncomputable section

namespace w387988

open Polynomial

theorem w488273 {f : ℤ[X]} (hf : f ≠ 0) {e H : ℕ} (he : f.natDegree ≤ e)
    (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) {α x : ℝ} (hα : (f.map (Int.castRingHom ℝ)).eval α = 0)
    (hx : |x - α| ≤ 1) :
    |(f.map (Int.castRingHom ℝ)).eval x| ≤ ((e + 1) ^ 2 * (H + 3) ^ (e + 1) : ℕ) * |x - α| := by
  classical
  set g := f.map (Int.castRingHom ℝ) with hg
  have hcoeff : ∀ i, |g.coeff i| ≤ (H : ℝ) := fun i => by
    rw [hg, coeff_map, eq_intCast]; exact_mod_cast hH i
  have hg0 : g ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 hf
  have w795580 : g.natDegree = f.natDegree := natDegree_map_eq_of_injective (RingHom.injective_int _) f
  have w432456 : |α| ≤ H + 1 := by
    have hlc : 1 ≤ ‖g.leadingCoeff‖₊ := by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, leadingCoeff, w795580, hg, coeff_map,
        eq_intCast, NNReal.coe_one]
      exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 hf)
    have hsup : (Finset.range g.natDegree).sup (‖g.coeff ·‖₊) ≤ (H : NNReal) :=
      Finset.sup_le fun i _ => by
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_natCast]; exact hcoeff i
    have hb : cauchyBound g ≤ (H : NNReal) + 1 := by
      unfold cauchyBound
      gcongr
      exact (div_le_self zero_le hlc).trans hsup
    have h := NNReal.coe_lt_coe.2 ((IsRoot.norm_lt_cauchyBound hg0 hα).trans_le hb)
    rw [coe_nnnorm, Real.norm_eq_abs] at h
    push_cast at h
    exact h.le
  have hxR : |x| ≤ H + 2 := by have := abs_sub_abs_le_abs_sub x α; linarith
  have hlt : g.natDegree < e + 1 := by omega
  have key : g.eval x = ∑ i ∈ Finset.range (e + 1), g.coeff i * (x ^ i - α ^ i) := by
    have hα' := eval_eq_sum_range' hlt α
    rw [hα] at hα'
    rw [eval_eq_sum_range' hlt x]
    simp only [mul_sub, Finset.sum_sub_distrib, ← hα', sub_zero]
  have w220495 : ∀ i ∈ Finset.range (e + 1),
      |g.coeff i * (x ^ i - α ^ i)| ≤ ((H + 3 : ℝ) * (e + 1) * (H + 3) ^ e) * |x - α| := by
    intro i hi
    have hi' : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h2 : max |x| |α| ^ (i - 1) ≤ (H + 3 : ℝ) ^ e :=
      calc max |x| |α| ^ (i - 1) ≤ (H + 3 : ℝ) ^ (i - 1) :=
            pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg x)) (max_le (by linarith) (by linarith)) _
        _ ≤ (H + 3 : ℝ) ^ e := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)]) (by omega)
    have h3 : (i : ℝ) ≤ e + 1 := by exact_mod_cast (by omega : i ≤ e + 1)
    have hp : |x ^ i - α ^ i| ≤ |x - α| * (e + 1) * (H + 3) ^ e :=
      (abs_pow_sub_pow_le x α i).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)) h2 (by positivity) (by positivity))
    have hc : |g.coeff i| ≤ H + 3 := (hcoeff i).trans (by linarith)
    rw [abs_mul]
    calc |g.coeff i| * |x ^ i - α ^ i| ≤ (H + 3) * (|x - α| * (e + 1) * (H + 3) ^ e) :=
          mul_le_mul hc hp (abs_nonneg _) (by positivity)
      _ = ((H + 3 : ℝ) * (e + 1) * (H + 3) ^ e) * |x - α| := by ring
  rw [key]
  calc |∑ i ∈ Finset.range (e + 1), g.coeff i * (x ^ i - α ^ i)|
      ≤ ∑ i ∈ Finset.range (e + 1), |g.coeff i * (x ^ i - α ^ i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (e + 1), ((H + 3 : ℝ) * (e + 1) * (H + 3) ^ e) * |x - α| :=
        Finset.sum_le_sum w220495
    _ = ((e + 1) ^ 2 * (H + 3) ^ (e + 1) : ℕ) * |x - α| := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end w387988
