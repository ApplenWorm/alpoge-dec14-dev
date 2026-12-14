module
public import P.M19990

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v074912

section w991617
open MvPolynomial

private def w681076 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem w957814 {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : w681076 P = ∑ a ∈ S, (P.coeff a).natAbs := by
  unfold w681076
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [MvPolynomial.notMem_support_iff.mp ha]

private theorem w379076 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    w681076 (P + Q) ≤ w681076 P + w681076 Q := by
  classical
  rw [w957814 (P + Q) (S := P.support ∪ Q.support) support_add,
    w957814 P Finset.subset_union_left, w957814 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem w981166 {σ : Type} (P : MvPolynomial σ ℤ) : w681076 (-P) = w681076 P := by
  simp [w681076, support_neg]

private theorem w608056 {σ : Type} (s : σ →₀ ℕ) (c : ℤ) : w681076 (monomial s c) = c.natAbs := by
  classical
  rw [w957814 _ (S := {s}) support_monomial_subset]
  simp

private theorem w806114 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    w681076 (P * Q) ≤ w681076 P * w681076 Q := by
  have hz : w681076 (0 : MvPolynomial σ ℤ) = 0 := by simp [w681076]
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (Finset.le_sum_of_subadditive w681076 hz.le w379076 _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => Finset.le_sum_of_subadditive w681076 hz.le w379076 _ _).trans ?_
  simp only [monomial_mul_monomial, w608056, Int.natAbs_mul]
  rw [w681076, w681076, Finset.sum_mul_sum]

private theorem w231464 {σ : Type} (b : ℕ) : v992012 b (0 : MvPolynomial σ ℤ) := by
  simp [v992012]

private theorem w536785 {σ : Type} {b g : ℕ} {P c w : MvPolynomial σ ℤ} (hP : v992012 b P)
    (hc : v992012 b c) (hw : v992012 g w) : v992012 (b + g + 1) (P - c * w) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (by have := hP.1; omega) ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (by have := hc.1; have := hw.1; omega)
  · have h1 : w681076 (P - c * w) ≤ w681076 P + w681076 c * w681076 w := by
      rw [sub_eq_add_neg]
      exact (w379076 _ _).trans (by rw [w981166]; exact Nat.add_le_add_left (w806114 _ _) _)
    have h2 : w681076 c * w681076 w ≤ 2 ^ b * 2 ^ g := Nat.mul_le_mul hc.2 hw.2
    have h3 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    have h4 : 2 ^ b ≤ 2 ^ b * 2 ^ g := Nat.le_mul_of_pos_right _ h3
    have h5 : w681076 P ≤ 2 ^ b := hP.2
    show w681076 (P - c * w) ≤ 2 ^ (b + g + 1)
    rw [pow_succ, pow_add]
    linarith

end w991617

open Polynomial

private theorem w312718 {σ : Type} {W : Polynomial (MvPolynomial σ ℤ)} (hW : W.Monic)
    (hd : 1 ≤ W.natDegree) (k : ℕ) :
    X ^ (k + 1) %ₘ W = X * (X ^ k %ₘ W) - C ((X ^ k %ₘ W).coeff (W.natDegree - 1)) * W := by
  set r := X ^ k %ₘ W with hr
  set c := r.coeff (W.natDegree - 1)
  have w547309 : W ≠ 0 := hW.ne_zero
  have hrd : r.degree < W.natDegree := by
    rw [← degree_eq_natDegree w547309]; exact degree_modByMonic_lt _ hW
  have w795580 : (X * r - C c * W).degree < W.degree := by
    rw [degree_eq_natDegree w547309, degree_lt_iff_coeff_zero]
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [coeff_sub, coeff_X_mul, coeff_C_mul]
    rcases hm.lt_or_eq with hlt | heq
    · rw [coeff_eq_zero_of_degree_lt (hrd.trans_le (by exact_mod_cast (by omega : W.natDegree ≤ m))),
        coeff_eq_zero_of_natDegree_lt hlt]
      simp
    · have h1 : m = W.natDegree - 1 := by omega
      rw [← heq, ← Polynomial.leadingCoeff, hW.leadingCoeff, h1]
      simp [c]
  rw [← (modByMonic_eq_self_iff hW).mpr w795580]
  refine modByMonic_eq_of_dvd_sub hW ⟨X * (X ^ k /ₘ W) + C c, ?_⟩
  have h := modByMonic_add_div (X ^ k) W
  rw [← hr] at h
  linear_combination (-X) * h

theorem w574888 : w328914 := by
  intro σ g k W hW w703229
  by_cases w537358 : W = 1
  · subst w537358
    intro j
    simpa [modByMonic_one] using w231464 _
  have hd : 1 ≤ W.natDegree := by
    by_contra h
    exact w537358 (hW.natDegree_eq_zero.mp (by omega))
  induction k with
  | zero =>
    intro j
    have h1 : (1 : Polynomial (MvPolynomial σ ℤ)) %ₘ W = 1 := by
      rw [modByMonic_eq_self_iff hW, degree_one, degree_eq_natDegree hW.ne_zero]
      exact_mod_cast (by omega : 0 < W.natDegree)
    rw [pow_zero, h1, coeff_one]
    split_ifs
    · simp [v992012]
    · exact w231464 _
  | succ k ih =>
    intro j
    rw [w312718 hW hd, coeff_sub, coeff_C_mul]
    have hb : (g + 1) * (k + 1) = (g + 1) * k + g + 1 := by ring
    rw [hb]
    refine w536785 ?_ (ih _) (w703229 j)
    rcases j with _ | j
    · rw [coeff_X_mul_zero]; exact w231464 _
    · rw [coeff_X_mul]; exact ih j

end w439130.V.w618655.v074912
