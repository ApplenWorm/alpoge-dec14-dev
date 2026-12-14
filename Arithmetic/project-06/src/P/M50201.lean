import P.M89961
import P.M80113
import P.M25162
import P.M80410

noncomputable section
namespace w439130.w660845
open Polynomial

namespace w450078

variable {K : Type} [Field K]

theorem w901776 (a N : ℕ) (G : K[X][X]) : w781207 (w857822 a N G) = G := by
  simp only [w781207, w857822, Polynomial.sum_def, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, one_pow, mul_one]
  conv_rhs => rw [G.as_sum_support_C_mul_X_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  conv_rhs => rw [(G.coeff i).as_sum_support_C_mul_X_pow, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Polynomial.algebraMap_apply]

theorem w747552 (P : MvPolynomial (Fin 3) K) : derivative (w781207 P) = w781207 (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [w781207]
  | add P Q hP hQ => simp only [w781207, map_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [w781207, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    rw [hP]; fin_cases j <;> simp [MvPolynomial.pderiv_X] <;> ring

theorem w052056 (P : MvPolynomial (Fin 3) K) : D.v409239 (w781207 P) = w781207 (MvPolynomial.pderiv 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [w781207, Polynomial.algebraMap_apply, D.w764091]
  | add P Q hP hQ => simp only [w781207, map_add, D.w673528] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [w781207, map_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    fin_cases j
    · simp [MvPolynomial.pderiv_X, D.w136953, hP]; ring
    · simp [MvPolynomial.pderiv_X, D.w727980, hP]; ring
    · simpa [MvPolynomial.pderiv_X, Pi.single_apply] using hP

theorem w456873 (P : MvPolynomial (Fin 3) K) :
    w781207 P = ∑ m ∈ P.support, C (C (P.coeff m) * X ^ m 0) * X ^ m 1 := by
  conv_lhs => rw [P.as_sum]
  simp only [w781207, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [Polynomial.algebraMap_apply]; ring

theorem w581152 {a N d e : ℕ} (hN : 1 ≤ N) {P : MvPolynomial (Fin 3) K}
    (hP : P.IsWeightedHomogeneous (w831172 a N) d) (hd : d = 2 * N * e) : D.w654877 a e (w781207 P) := by
  rw [D.w719129]
  intro i j hij
  rw [w456873, finsetSum_coeff, finsetSum_coeff] at hij
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul_X_pow', coeff_C] at hm0
  by_cases h1 : m 1 ≤ i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hm0
    split_ifs at hm0 with h2
    · rw [coeff_C_mul_X_pow] at hm0
      split_ifs at hm0 with h3
      · have hw := hP (MvPolynomial.mem_support_iff.mp hm)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at hw
        rw [show w831172 a N 0 = 2 * N from rfl, show w831172 a N 1 = 2 * N * a from rfl, show w831172 a N 2 = 1 from rfl,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, hd] at hw
        have hi : i = m 1 := by omega
        subst hi h3
        have key : 2 * N * (m 0 + a * m 1) ≤ 2 * N * e := by rw [← hw]; nlinarith [Nat.zero_le (m 2)]
        exact_mod_cast Nat.le_of_mul_le_mul_left key (by omega)
      · exact (hm0 rfl).elim
    · exact (hm0 (by simp)).elim
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hm0; exact (hm0 (by simp)).elim

theorem w874895 {a N : ℕ} {G : K[X][X]} (hm : G.Monic) (w795580 : G.natDegree = N) (hN : 1 ≤ N)
    (hw : D.w654877 a (a * N) G) : (Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))).natDegree ≤ a * N * (N - 1) := by
  have hw' : D.w654877 a ((a * N : ℕ) : ℤ) G := by push_cast; exact hw
  have hd : D.w654877 a ((a * (N - 1) : ℕ) : ℤ) (derivative G) := by
    have := (D.w863053 K a).2.2.2.2.1 _ _ hw
    convert this using 1; push_cast [Nat.cast_sub hN]; ring
  have h1 := D.w066448 K a N (a * (N - 1)) G (derivative G) hm w795580 hw' hd N le_rfl
  rw [Nat.sub_self] at h1
  have hnorm : Algebra.norm K[X] (AdjoinRoot.mk G (derivative G)) = C ((-1) ^ G.natDegree) *
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hm).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff 0 := by
    rw [Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hm).basis, Matrix.det_eq_sign_charpoly_coeff]
    simp
  rw [hnorm]
  calc _ ≤ _ := natDegree_C_mul_le _ _
    _ ≤ N * (a * (N - 1)) := h1
    _ = a * N * (N - 1) := by ring

end w450078

theorem w904113 : w450078 := by
  intro p _ K _ _ a N l G C0 hD hirr hC
  have hm := hD.shape.monic
  have w795580 := hD.shape.deg
  have hN := hD.N2
  have hw : D.w654877 a (a * N) G := by
    intro i hi
    have w999028 : i ≤ N := w795580 ▸ le_natDegree_of_ne_zero hi
    have h : (G.coeff i).natDegree + a * i ≤ a * N :=
      calc (G.coeff i).natDegree + a * i ≤ a * (N - i) + a * i := Nat.add_le_add_right (hD.shape.wt i) _
        _ = a * N := by rw [← mul_add, Nat.sub_add_cancel w999028]
    exact_mod_cast h
  have h1 : w781207 (MvPolynomial.pderiv 1 (w857822 a N G)) = derivative G := by
    rw [← w450078.w747552, w450078.w901776]
  have h0 : w781207 (MvPolynomial.pderiv 0 (w857822 a N G)) = D.v409239 G := by
    rw [← w450078.w052056, w450078.w901776]
  have h2 := w450078.w901776 a N G
  have hX1 : w781207 (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) = X := by simp [w781207]
  have w966046 : w781207 (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) = C X := by simp [w781207]
  refine ⟨D.w159106 G hm, ?_⟩
  refine ⟨hD.a1, hN, hm, w795580, hw, hirr, rfl, hD.ne, w450078.w874895 hm w795580 (by omega) hw,
    D.w920787 D.w863053 D.w066448 hm w795580 (by omega) hw,
    D.w629724 G hm, ?_, ?_, ?_, ?_⟩
  · have := w450078.w581152 (e := p * a * N) (by omega) hC.hom (by ring)
    exact_mod_cast this
  · rw [w450078.w747552, hC.w849597 1]
    simp only [w781207] at h1 h2 hX1 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, hX1]
  · rw [w450078.w052056, hC.w849597 0]
    simp only [w781207] at h0 h2 w966046 ⊢
    simp only [map_sub, map_mul, map_pow, h0, h2, w966046, D.w504903]
  · refine ⟨(l : K[X][X]), -1, fun h hΔ hn => hD.R h hΔ ?_⟩
    rwa [neg_one_mul, ← sub_eq_add_neg] at hn

end w439130.w660845
