module
public import P.M04352

@[expose] public section

namespace w387988.w875162.w445806

open MvPolynomial Finset

private lemma w999688 {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ))
    (hs : P.support ⊆ s) : v563674 P = ∑ m ∈ s, (P.coeff m).natAbs := by
  unfold v563674
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm, Int.natAbs_zero]

private lemma w563718 {σ : Type} : v563674 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [v563674]

private lemma w824273 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    v563674 (P + Q) ≤ v563674 P + v563674 Q := by
  classical
  rw [w999688 (P + Q) (P.support ∪ Q.support) support_add,
    w999688 P _ subset_union_left,
    w999688 Q _ subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private lemma w747728 {σ ι : Type} (s : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    v563674 (∑ i ∈ s, P i) ≤ ∑ i ∈ s, v563674 (P i) :=
  Finset.le_sum_of_subadditive v563674 w563718.le w824273 s P

private lemma w430900 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    v563674 (monomial m c : MvPolynomial σ ℤ) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · subst hc
    simp [v563674]
  · simp [v563674, support_monomial, hc, coeff_monomial]

private lemma w757165 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    v563674 (P * Q) ≤ v563674 P * v563674 Q := by
  classical
  have hPQ : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [monomial_mul_monomial]
  rw [hPQ]
  refine (w747728 _ _).trans ?_
  calc ∑ a ∈ P.support, v563674 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b))
      ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs := by
        refine Finset.sum_le_sum fun a _ => (w747728 _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [w430900, Int.natAbs_mul]
    _ = v563674 P * v563674 Q := by
        rw [v563674, v563674, Finset.sum_mul_sum]

private lemma w499154 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    v563674 (rename f P) ≤ v563674 P := by
  classical
  have hP : rename f P = ∑ a ∈ P.support, monomial (Finsupp.mapDomain f a) (P.coeff a) := by
    conv_lhs => rw [P.as_sum]
    simp_rw [map_sum, rename_monomial]
  rw [hP]
  refine (w747728 _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [w430900]

theorem w215797 : w877795 := by
  intro σ τ f
  refine ⟨fun ι s P => w747728 s P, w757165, w499154 f, fun c => ?_, fun i => ?_⟩
  · rw [← monomial_zero', w430900]
  · rw [X, w430900, Int.natAbs_one]

end w387988.w875162.w445806
