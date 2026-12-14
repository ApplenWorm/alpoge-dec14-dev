module
public import P.M03397
import P.M99787

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Polynomial w351061

private theorem w180402 {F ι : Type} [Field F] [NumberField F] (s : Finset ι)
    (g : ι → F) : ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [w080101 (g a) (∑ i ∈ s, g i)]

theorem w352899 : w950902 := by
  intro F _ _ p p' e e' H H' hH w837062 hp hp' hpc w661135 n
  have hpos : 0 ≤ ((e : ℝ) + e' + 2) ^ 2 * (1 + H + H') := by positivity
  by_cases hn : n ≤ e + e'
  · rw [coeff_mul]
    refine (w180402 _ _).trans ?_
    have w463900 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    have w220495 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal n,
        ht (p.coeff x.1 * p'.coeff x.2) + Real.log 2 ≤ 1 + H + H' := by
      intro x _
      linarith [w748277 (p.coeff x.1) (p'.coeff x.2), hpc x.1, w661135 x.2]
    have w725415 : (n : ℝ) + 1 ≤ ((e : ℝ) + e' + 2) ^ 2 := by
      have h1 : (n : ℝ) ≤ e + e' := by exact_mod_cast hn
      have h2 : (0 : ℝ) ≤ e + e' := by positivity
      nlinarith
    calc ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
          (ht (p.coeff x.1 * p'.coeff x.2) + Real.log 2)
        ≤ ∑ _x ∈ Finset.HasAntidiagonal.antidiagonal n, (1 + H + H') := Finset.sum_le_sum w220495
      _ = ((n : ℝ) + 1) * (1 + H + H') := by
        rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
        push_cast
        ring
      _ ≤ ((e : ℝ) + e' + 2) ^ 2 * (1 + H + H') :=
        mul_le_mul_of_nonneg_right w725415 (by linarith)
  · replace hn := Nat.lt_of_not_le hn
    have w795580 : (p * p').natDegree < n :=
      lt_of_le_of_lt (natDegree_mul_le.trans (add_le_add hp hp')) hn
    rw [coeff_eq_zero_of_natDegree_lt w795580, w158926]
    exact hpos

end w387988.w897473
