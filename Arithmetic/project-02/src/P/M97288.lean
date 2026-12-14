import P.M83199

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w439130.w705092.w151119.w438592.v100749.w274482

open w439130.w705092.w151119

variable {K : Type} [Field K]

private lemma w877722 {G : w042895 K} {A : Type} [CommRing A] [Algebra K A] (t : A) :
    aeval ![Polynomial.C t, 1, Polynomial.X] G =
      ∑ d ∈ G.support, Polynomial.C (algebraMap K A (G.coeff d) * t ^ d 0) * Polynomial.X ^ d 2 := by
  rw [aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one, Polynomial.algebraMap_apply,
    Polynomial.C_mul, Polynomial.C_pow]
  ring

private lemma w785059 {δ : ℕ} {G : w042895 K} {X : Fin 3 → K⸨X⸩} (hP : w747219 δ G X) :
    IsIntegral (Algebra.adjoin K {X 0}) (X 2) := by
  obtain ⟨hG, -, hc, -, h1, ρ, hB⟩ := hP
  set t : Algebra.adjoin K {X 0} := ⟨X 0, Algebra.subset_adjoin rfl⟩
  have w795580 : ∀ d ∈ G.support, d 0 + d 1 + d 2 = δ := by
    intro d hd
    by_contra w713276
    refine (mem_support_iff.mp hd) (hG.coeff_eq_zero ?_)
    rwa [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  refine ⟨aeval ![Polynomial.C t, 1, Polynomial.X] G, ?_, ?_⟩
  · rw [w877722]
    refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one δ ?_ ?_
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := w795580 d hd; omega)
    · rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single (Finsupp.single 2 δ)]
      · simp [hc]
      · intro d hd w713276
        rw [ite_eq_right_iff]
        intro he
        exfalso
        apply w713276
        have := w795580 d hd
        ext i
        fin_cases i <;> simp <;> omega
      · intro hn
        exact absurd (mem_support_iff.mpr (by rw [hc]; exact one_ne_zero)) hn
  · rw [← Polynomial.aeval_def]
    have key : ∀ H : w042895 K, Polynomial.aeval (X 2) (aeval ![Polynomial.C t, 1, Polynomial.X] H) =
        aeval X H := by
      intro H
      rw [← AlgHom.restrictScalars_apply K, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      refine congrArg (fun v => aeval v H) (funext fun i => ?_)
      fin_cases i <;> simp [t, h1]
    rw [key, hB.1]

private lemma w713358 {P S : Subalgebra K K⸨X⸩} (w572634 : P ≤ S) {f : K⸨X⸩} (hf : f ∈ S)
    (r : Polynomial P) : Polynomial.aeval f r ∈ S := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem (w572634 a.2) (pow_mem hf n)

private lemma w981106 {P S : Subalgebra K K⸨X⸩} (w572634 : P ≤ S) {f : K⸨X⸩}
    (hf : f ∈ S) (w029106 : f ≠ 0) :
    ∀ (n : ℕ) (q : Polynomial P), q.natDegree ≤ n → q ≠ 0 → Polynomial.aeval f q = 0 →
      ∃ c : P, c ≠ 0 ∧ ∃ f' ∈ S, f * f' = (c : K⸨X⸩) := by
  intro n
  induction n with
  | zero =>
    intro q hd w190203 hq
    rw [Polynomial.eq_C_of_natDegree_le_zero hd] at hq w190203
    rw [Polynomial.aeval_C] at hq
    have hc0 : q.coeff 0 = 0 := Subtype.ext hq
    exact (w190203 (by rw [hc0, map_zero])).elim
  | succ n ih =>
    intro q hd w190203 hq
    have hsplit := Polynomial.divX_mul_X_add q
    by_cases h0 : q.coeff 0 = 0
    · have hq' : Polynomial.aeval f q.divX = 0 := by
        rw [← hsplit, h0, map_zero, add_zero, map_mul, Polynomial.aeval_X] at hq
        exact (mul_eq_zero.mp hq).resolve_right w029106
      refine ih q.divX ?_ ?_ hq'
      · rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega
      · intro h
        exact w190203 (by rw [← hsplit, h, h0]; simp)
    · refine ⟨q.coeff 0, h0, -Polynomial.aeval f q.divX, neg_mem (w713358 w572634 hf _), ?_⟩
      rw [← hsplit, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hq
      have : (algebraMap P K⸨X⸩ (q.coeff 0)) = ((q.coeff 0 : P) : K⸨X⸩) := rfl
      rw [this] at hq
      linear_combination -hq

theorem w887086 {δ : ℕ} {G : w042895 K} {X : Fin 3 → K⸨X⸩} (hP : w747219 δ G X)
    {f : K⸨X⸩} (hf : f ∈ (aeval (R := K) X).range) (w029106 : f ≠ 0) :
    ∃ f' ∈ (aeval (R := K) X).range, ∃ N : Polynomial K, N ≠ 0 ∧ f * f' = Polynomial.aeval (X 0) N := by
  have w572634 : Algebra.adjoin K {X 0} ≤ (aeval (R := K) X).range :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨MvPolynomial.X 0, aeval_X _ _⟩)
  have hint : IsIntegral (Algebra.adjoin K {X 0}) f := by
    have hle : (aeval (R := K) X).range ≤ (integralClosure (Algebra.adjoin K {X 0}) K⸨X⸩).restrictScalars K := by
      rw [← Algebra.adjoin_range_eq_range_aeval, Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
      fin_cases i
      · exact isIntegral_algebraMap (R := Algebra.adjoin K {X 0}) (A := K⸨X⸩)
          (x := ⟨X 0, Algebra.subset_adjoin rfl⟩)
      · simp only [Fin.mk_one, Fin.isValue]
        rw [hP.2.2.2.2.1]
        exact isIntegral_one
      · exact w785059 hP
    exact hle hf
  obtain ⟨q, hqm, hq⟩ := hint
  obtain ⟨c, hc, f', hf', he⟩ := w981106 w572634 hf w029106 q.natDegree q le_rfl
    hqm.ne_zero (by rw [Polynomial.aeval_def]; exact hq)
  have hmem : (c : K⸨X⸩) ∈ (Polynomial.aeval (R := K) (X 0)).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact c.2
  obtain ⟨N, hN⟩ := hmem
  refine ⟨f', hf', N, ?_, by rw [he, ← hN]; rfl⟩
  rintro rfl
  apply hc
  exact Subtype.ext (by simpa using hN.symm)

end w439130.w705092.w151119.w438592.v100749.w274482
