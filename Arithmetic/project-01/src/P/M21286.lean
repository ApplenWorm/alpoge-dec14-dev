import Mathlib

set_option autoImplicit false
namespace w258468.w654792
open MvPolynomial NumberField

theorem v407508 {ι μ L : Type} [Fintype ι] [Fintype μ] [Field L] {b : ℕ} (s : ι ↪ μ) (z : μ → L) (h : ∀ m, m ∉ Set.range s → z m = 0)
    (a : (Fin b → Option μ) → ℤ) : aeval (z ∘ s) (∑ w : Fin b → Option ι, C (a (Option.map s ∘ w)) * ∏ j, (w j).elim 1 X : MvPolynomial ι ℤ) =
      aeval z (∑ w : Fin b → Option μ, C (a w) * ∏ j, (w j).elim 1 X : MvPolynomial μ ℤ) := by
  simp only [map_sum, map_mul, map_prod, aeval_C]
  refine Fintype.sum_of_injective (Option.map s ∘ ·) (Option.map_injective s.injective).comp_left _ _ (fun w n => ?_) fun w => ?_
  · have : ∃ j, w j ∉ Set.range (Option.map s) := by
      by_contra c
      push Not at c
      choose v w573381 using c
      exact n ⟨v, funext w573381⟩
    obtain ⟨j, hj⟩ := this
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
    cases e : w j with
    | none => exact absurd ⟨none, e.symm⟩ hj
    | some m => simpa using h m fun ⟨i, q⟩ => hj ⟨some i, by rw [e, ← q]; rfl⟩
  · congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Function.comp_apply]
    cases w j <;> simp

theorem w986635 {ι : Type} (i : ι) {b : ℕ} (h : 1 ≤ b) : (X i : MvPolynomial ι ℤ).totalDegree ≤ b ∧ ∀ α, ((X i : MvPolynomial ι ℤ).coeff α).natAbs ≤ b := by
  classical
  refine ⟨(totalDegree_X i).trans_le h, fun α => ?_⟩
  rw [X, coeff_monomial]
  split_ifs <;> simp [h]

theorem rel {ι : Type} (τ : ι → ℚ) (i : ι) {c b : ℕ}
    (h : Height.logHeight₁ (τ i) ≤ (2 * Module.finrank ℚ ℚ) ^ c * (1 + Real.log (1 : ℕ) + Real.log |(discr ℚ : ℝ)|)) (l : 3 ^ 2 ^ c ≤ b) :
    ∃ P : MvPolynomial ι ℤ, P.totalDegree ≤ b ∧ (∀ α, (P.coeff α).natAbs ≤ b) ∧ aeval τ P = 0 ∧ P ≠ 0 := by
  classical
  have m : max (τ i).num.natAbs (τ i).den ≤ b := by
    rw [Rat.logHeight₁_eq_log_max, Rat.numberField_discr, Module.finrank_self, Real.log_le_iff_le_exp
      (Nat.cast_pos.2 (lt_max_of_lt_right (τ i).den_pos))] at h
    have e : Real.exp ((2 * ((1 : ℕ) : ℝ)) ^ c * (1 + Real.log (1 : ℕ) + Real.log |((1 : ℤ) : ℝ)|)) = Real.exp 1 ^ 2 ^ c := by
      rw [← Real.exp_nat_mul]; simp
    have : Real.exp 1 ^ 2 ^ c ≤ ((3 ^ 2 ^ c : ℕ) : ℝ) := by
      push_cast
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    exact (Nat.cast_le.1 (h.trans (e.trans_le this))).trans l
  have n : Finsupp.single i 1 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  have w747348 : 1 ≤ b := (τ i).den_pos.trans_le ((le_max_right _ _).trans m)
  refine ⟨monomial (Finsupp.single i 1) ((τ i).den : ℤ) - monomial 0 (τ i).num, (totalDegree_sub _ _).trans (max_le ?_ ?_), fun α => ?_, ?_, fun z => ?_⟩
  · exact (totalDegree_monomial_le _ _).trans (by simpa using w747348)
  · exact (totalDegree_monomial_le _ _).trans (by simp)
  · rw [coeff_sub, coeff_monomial, coeff_monomial]
    split_ifs with p q q
    · exact absurd (p.trans q.symm) n
    · simpa using (le_max_right _ _).trans m
    · simpa using (le_max_left _ _).trans m
    · simp
  · simp [aeval_monomial]
  · have := congrArg (·.coeff (Finsupp.single i 1)) z
    simp only [coeff_sub, coeff_monomial, n.symm, ↓reduceIte, sub_zero] at this
    exact (τ i).den_nz (Int.natCast_eq_zero.1 this)

end w258468.w654792
