import P.M16838

noncomputable section
namespace w439130.w611278.w960669.w077684
open Finset

def v272779 {n : ℕ} (k : Fin (n + 1)) (t : ℂ) : ℂ := (Lagrange.basis univ (fun m : Fin (n + 1) => ((m : ℕ) : ℂ)) k).eval t

theorem w142229 {n m : ℕ} (hm : m ≤ n) (t : ℂ) : t ^ m = ∑ k : Fin (n + 1), ((k : ℕ) : ℂ) ^ m * v272779 k t := by
  have h := Lagrange.eq_interpolate (s := univ) (v := fun m : Fin (n + 1) => ((m : ℕ) : ℂ)) (f := Polynomial.X ^ m)
    (fun a _ b _ e => Fin.ext (Nat.cast_injective e)) (by
      rw [Polynomial.degree_X_pow, card_univ, Fintype.card_fin]; exact_mod_cast Nat.lt_succ_of_le hm)
  simpa [Polynomial.eval_finsetSum, v272779] using congrArg (Polynomial.eval t) h

theorem w632766 {n : ℕ} (k : Fin (n + 1)) {t : ℂ} {S : ℝ} (ht : ‖t‖ ≤ S) :
    ‖v272779 k t‖ ≤ ((n + 1) * (1 + S)) ^ n := by
  rw [v272779, Lagrange.basis, Polynomial.eval_prod, norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (g := fun _ => (n + 1) * (1 + S)) fun m hm => ?_).trans_eq (by simp)
  have h₁ : (1 : ℝ) ≤ ‖((k : ℕ) : ℂ) - (m : ℕ)‖ := by
    have : ((k : ℕ) : ℤ) - (m : ℕ) ≠ 0 := fun e => (mem_erase.1 hm).1 (Fin.ext (by omega))
    have e : ((k : ℕ) : ℂ) - (m : ℕ) = ((((k : ℕ) : ℤ) - (m : ℕ) : ℤ) : ℂ) := by push_cast; rfl
    rw [e, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs this
  have h₂ : ((m : ℕ) : ℝ) ≤ n := Nat.cast_le.2 (Nat.le_of_lt_succ m.2)
  have h₃ := (norm_nonneg t).trans ht
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
    norm_mul, norm_inv]
  refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h₁)).trans ((norm_sub_le _ _).trans ?_)
  rw [Complex.norm_natCast]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h₃]

theorem w010771 : w713571 := by
  intro ι _ _ n Q ε hQ hε x
  have e : MvPolynomial.eval (fun i => (x i : ℂ)) Q =
      ∑ j : ι → Fin (n + 1), MvPolynomial.eval (fun i => ((j i : ℕ) : ℂ)) Q * ∏ i, v272779 (j i) (x i) := by
    simp only [MvPolynomial.eval_eq', sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun m hm => ?_
    simp only [mul_assoc, ← mul_sum, ← prod_mul_distrib]
    rw [prod_congr rfl fun i _ => w142229 ((MvPolynomial.monomial_le_degreeOf i hm).trans
      ((MvPolynomial.degreeOf_le_totalDegree Q i).trans hQ)) (x i), prod_univ_sum, Fintype.piFinset_univ]
  rw [e]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (ε * (((n + 1) * (1 + ∑ i, |x i|)) ^ n) ^ Fintype.card ι)
    fun j _ => ?_).trans_eq ?_)
  · rw [norm_mul, norm_prod]
    refine mul_le_mul (hε j) ((prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => w632766 (j i) ?_).trans_eq
      (by rw [prod_const, card_univ])) (prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans (hε j))
    rw [Complex.norm_real]
    exact single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (mem_univ i)
  · rw [card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, w892680]
    push_cast
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, add_mul n 1, pow_add, one_mul, mul_comm n (Fintype.card ι)]
    ring

end w439130.w611278.w960669.w077684
