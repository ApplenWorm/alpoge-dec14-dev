module
public import P.M96904

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial

namespace w879089

theorem w792077 {a b : ℤ} (hb : b ≠ 0) : (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
  have hb1 : (1 : ℝ) ≤ |(b : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hb
  exact hb1.trans (le_max_right _ _)

theorem w087354 {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, 1 / ((t : ℝ) + 1) ≤ ε ∧ 1 / ((t : ℝ) + 1) ≤ 1 := by
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨t, ht.le, ?_⟩
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]

theorem w622466 (m : ℕ) : (1 : ℝ) ≤ (w351061.w856042 m : ℝ) := by
  have h : 0 < w351061.w856042 m := by
    unfold w351061.w856042
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast h

theorem w059059 (f : ℤ[X]) (i : ℕ) :
    Real.log (max 1 |(f.coeff i : ℝ)|) ≤
      ∑ j ∈ Finset.range (f.natDegree + 1), Real.log (max 1 |(f.coeff j : ℝ)|) := by
  have hnn : ∀ j ∈ Finset.range (f.natDegree + 1), 0 ≤ Real.log (max 1 |(f.coeff j : ℝ)|) :=
    fun j _ => Real.log_nonneg (le_max_left _ _)
  by_cases hi : i ≤ f.natDegree
  · exact Finset.single_le_sum hnn (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hi)]
    simpa using Finset.sum_nonneg hnn

end w879089

open w879089 in
theorem w133019 : ∀ (w377546 : w769351), w879089 := by
  intro hR hI f hsep ε hε
  by_cases hn : f.natDegree < 2
  · refine ⟨1, one_pos, fun a b _ w713276 => ?_⟩
    have hb : b ≠ 0 := left_ne_zero_of_mul w713276
    have hn1 : (f.natDegree : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hn
    rw [one_mul]
    exact (Real.rpow_le_one_of_one_le_of_nonpos (w792077 hb) (by linarith)).trans (w622466 _)
  · have hn2 : 2 ≤ f.natDegree := not_lt.mp hn
    obtain ⟨t, w276637, w038255⟩ := w087354 hε
    obtain ⟨A, hA, w706694⟩ := hI f.natDegree t hn2
    set δ : ℝ := 1 / ((t : ℝ) + 1)
    set B : ℝ := ∑ j ∈ Finset.range (f.natDegree + 1), Real.log (max 1 |(f.coeff j : ℝ)|)
    refine ⟨Real.exp (-(((f.natDegree : ℝ) - 1 - δ) * A * (1 + B))), Real.exp_pos _, fun a b hab w713276 => ?_⟩
    have hb : b ≠ 0 := left_ne_zero_of_mul w713276
    have key := hR f.natDegree δ A hn2 w038255 hA w706694 f rfl hsep B (w059059 f) a b hab w713276
    refine le_trans ?_ key
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (w792077 hb) (by linarith)) (Real.exp_pos _).le

end w439130.w859866
