import P.M61093

noncomputable section
namespace w403962.w180618.w683542
open w439130
open D Polynomial

variable {F : Type} [Field F]

private def w654877 (n : ℕ) (P : (w387038 F)[X]) : Prop :=
  P.natDegree ≤ n ∧ ∀ i ≤ n, (P.coeff i).IsHomogeneous (n - i)

private theorem w502403 (n : ℕ) : w654877 n (0 : (w387038 F)[X]) :=
  ⟨by simp, fun i _ => by rw [coeff_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _⟩

private theorem w406458 {n : ℕ} {P Q : (w387038 F)[X]} (hP : w654877 n P) (hQ : w654877 n Q) : w654877 n (P + Q) :=
  ⟨natDegree_add_le_of_degree_le hP.1 hQ.1, fun i hi => by
    rw [coeff_add]; exact (hP.2 i hi).add (hQ.2 i hi)⟩

private theorem w519813 {n : ℕ} {P : (w387038 F)[X]} (c : w387038 F) (hc : c.IsHomogeneous 0) (hP : w654877 n P) :
    w654877 n (Polynomial.C c * P) :=
  ⟨(natDegree_C_mul_le _ _).trans hP.1, fun i hi => by
    rw [coeff_C_mul]
    have h := hc.mul (hP.2 i hi)
    rwa [zero_add] at h⟩

private theorem w554654 {m n : ℕ} {P Q : (w387038 F)[X]} (hP : w654877 m P) (hQ : w654877 n Q) :
    w654877 (m + n) (P * Q) := by
  refine ⟨natDegree_mul_le.trans (add_le_add hP.1 hQ.1), fun i _ => ?_⟩
  rw [coeff_mul]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h1 : x.1 ≤ m
  · by_cases h2 : x.2 ≤ n
    · have h := (hP.2 _ h1).mul (hQ.2 _ h2)
      rwa [show m - x.1 + (n - x.2) = m + n - i by omega] at h
    · rw [coeff_eq_zero_of_natDegree_lt (hQ.1.trans_lt (not_le.mp h2)), mul_zero]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  · rw [coeff_eq_zero_of_natDegree_lt (hP.1.trans_lt (not_le.mp h1)), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

private theorem w667225 : w654877 0 (1 : (w387038 F)[X]) :=
  ⟨by simp, fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [coeff_one_zero]
    exact MvPolynomial.isHomogeneous_one _ _⟩

private theorem w825072 {n : ℕ} {P : (w387038 F)[X]} (hP : w654877 n P) (k : ℕ) : w654877 (k * n) (P ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact w667225
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact w554654 ih hP

private theorem w089009 : w654877 1 (Polynomial.X : (w387038 F)[X]) := by
  refine ⟨natDegree_X_le, fun i hi => ?_⟩
  interval_cases i
  · rw [coeff_X_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
  · rw [coeff_X_one]; exact MvPolynomial.isHomogeneous_one _ _

private theorem w318557 (A c : w387038 F) (hA : A.IsHomogeneous 1) (hc : c.IsHomogeneous 0) :
    w654877 1 (Polynomial.C A + Polynomial.C c * Polynomial.X) := by
  refine ⟨by rw [add_comm]; exact natDegree_linear_le, fun i hi => ?_⟩
  interval_cases i
  · simpa using hA
  · simpa using hc

private theorem w001318 (u : F) : w654877 1
    (Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X) :=
  w318557 _ _ (MvPolynomial.isHomogeneous_X _ _) (MvPolynomial.isHomogeneous_C _ _)

private theorem w820086 (v : F) : w654877 1 (Polynomial.C (MvPolynomial.X 1) + Polynomial.C
    (MvPolynomial.C v) * Polynomial.X) :=
  w318557 _ _ (MvPolynomial.isHomogeneous_X _ _) (MvPolynomial.isHomogeneous_C _ _)

private theorem w976644 (u v : F) (s : Fin 3 →₀ ℕ) (c : F) :
    w667821 u v (MvPolynomial.monomial s c) = Polynomial.C (MvPolynomial.C c) *
      (((Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X) ^ s
          0 * Polynomial.X ^ s 1) *
        (Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X) ^ s
            2) := by
  rw [w667821, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three]
  simp only [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private theorem w272986 (u v : F) (s : Fin 3 →₀ ℕ) (c : F) :
    w654877 (s 0 + s 1 + s 2) (w667821 u v (MvPolynomial.monomial s c)) := by
  rw [w976644]
  refine w519813 _ (MvPolynomial.isHomogeneous_C _ _) ?_
  have h := w554654 (w554654 (w825072 (w001318 u) (s 0)) (w825072 w089009 (s 1)))
    (w825072 (w820086 v) (s 2))
  simpa only [mul_one] using h

private theorem w288017 (u v : F) (s : Fin 3 →₀ ℕ) (c : F) :
    (w667821 u v (MvPolynomial.monomial s c)).coeff (s 0 + s 1 + s 2) =
      MvPolynomial.C (MvPolynomial.eval ![u, 1, v] (MvPolynomial.monomial s c)) := by
  have h0 := (w825072 (w001318 u) (s 0)).1
  have h1 := (w825072 (w089009 (F := F)) (s 1)).1
  have h2 := (w825072 (w820086 v) (s 2)).1
  have p0 := coeff_pow_of_natDegree_le (m := s 0) (w001318 u).1
  have p2 := coeff_pow_of_natDegree_le (m := s 2) (w820086 v).1
  rw [mul_one] at h0 h1 h2 p0 p2
  rw [w976644, coeff_C_mul, coeff_mul_add_eq_of_natDegree_le
      (natDegree_mul_le.trans (add_le_add h0 h1)) h2,
    coeff_mul_add_eq_of_natDegree_le h0 h1, p0, p2, coeff_X_pow_self, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_C, one_ne_zero, ite_false, zero_add,
      mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_pow,
    map_mul, map_pow]

theorem w616339 {N : ℕ} {G : MvPolynomial (Fin 3) F} (hH : G.IsHomogeneous N) {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) : w042895 1 N (w043798 G u v) := by
  classical
  have hsum : w667821 u v G = ∑ s ∈ G.support, w667821 u v (MvPolynomial.monomial s (G.coeff s)) := by
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
  have w795580 : ∀ s ∈ G.support, s 0 + s 1 + s 2 = N := fun s hs => by
    have h := hH (MvPolynomial.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using h
  have hW : w654877 N (w667821 u v G) := by
    rw [hsum]
    refine Finset.sum_induction _ (w654877 N) (fun _ _ => w406458) (w502403 N) fun s hs => ?_
    rw [← w795580 s hs]
    exact w272986 u v s _
  have hlead : (w667821 u v G).coeff N = MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G) := by
    rw [hsum, finsetSum_coeff]
    conv_rhs => rw [G.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← w795580 s hs, w288017]
  have hM : w654877 N (w043798 G u v) := w519813 _ (MvPolynomial.isHomogeneous_C _ _) hW
  have w313712 : (w043798 G u v).coeff N = 1 := by
    rw [w043798, coeff_C_mul, hlead, ← map_mul, inv_mul_cancel₀ hc, map_one]
  have w083233 : (w043798 G u v).natDegree = N :=
    natDegree_eq_of_le_of_coeff_ne_zero hM.1 (by rw [w313712]; exact one_ne_zero)
  refine ⟨?_, w083233, fun i hi => ?_⟩
  · show (w043798 G u v).leadingCoeff = 1
    rw [leadingCoeff, w083233, w313712]
  · rw [one_mul]
    exact hM.2 i hi

end w403962.w180618.w683542
