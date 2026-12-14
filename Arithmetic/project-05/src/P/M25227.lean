module

public import P.M43313

@[expose] public section

noncomputable section

namespace w439130.w408040.w064542

open MvPolynomial Finset

abbrev w096365 (n N : ℕ) : Finset (Fin n →₀ ℕ) := finsuppAntidiag univ N

lemma w351734 (n N : ℕ) :
    (w096365 n N : Set (Fin n →₀ ℕ)) = {μ | μ.degree = N} := by
  ext μ
  simp [Finsupp.degree_eq_sum]

def w537575 (K : Type) [Field K] (n N : ℕ) :
    Module.Basis (w096365 n N : Set (Fin n →₀ ℕ)) K (homogeneousSubmodule (Fin n) K N) :=
  Finsupp.basisSingleOne.map
    ((AddMonoidAlgebra.supportedEquivFinsupp (R := K) (S := K) _).symm ≪≫ₗ
      LinearEquiv.ofEq _ _ (by rw [homogeneousSubmodule_eq_finsupp_supported, w351734]))

lemma w424716 (K : Type) [Field K] (n N : ℕ) (μ : (w096365 n N : Set (Fin n →₀ ℕ))) :
    (w537575 K n N μ : MvPolynomial (Fin n) K) = monomial (μ : Fin n →₀ ℕ) 1 := by
  ext m
  simp only [w537575, coeff_monomial, AddMonoidAlgebra.supportedEquivFinsupp]
  simp
  rw [Finsupp.supportedEquivFinsupp_symm_single, Finsupp.single_apply]

lemma w052243 {K : Type} [Field K] {n : ℕ} (d : Fin n → K) (μ : Fin n →₀ ℕ) :
    subst (Matrix.diagonal d) (monomial μ (1 : K)) = C (∏ i, d i ^ μ i) * monomial μ 1 := by
  have h : (fun i => ∑ j, C (Matrix.diagonal d i j) * X j) = fun i => C (d i) * (X i : MvPolynomial (Fin n) K) := by
    funext i
    simp [Matrix.diagonal_apply, apply_ite C, ite_mul]
  simp [subst, h, monomial_eq, Finsupp.prod_fintype, mul_pow, Finset.prod_mul_distrib]

lemma w052106 {K : Type} [Field K] {n : ℕ} (d : Fin n → K) (N : ℕ)
    (μ : (w096365 n N : Set (Fin n →₀ ℕ))) :
    w185053 (Matrix.diagonal d) N (w537575 K n N μ) =
      (∏ i, d i ^ (μ : Fin n →₀ ℕ) i) • w537575 K n N μ := by
  apply Subtype.ext
  change subst (Matrix.diagonal d) (w537575 K n N μ : MvPolynomial (Fin n) K) = _
  rw [Submodule.coe_smul, w424716, w052243, smul_eq_C_mul]

lemma w416307 {K : Type} [Field K] {n : ℕ} (d : Fin n → K) (N : ℕ) :
    LinearMap.det (w185053 (Matrix.diagonal d) N) = ∏ i, d i ^ ∑ μ ∈ w096365 n N, μ i := by
  classical
  have hM : LinearMap.toMatrix (w537575 K n N) (w537575 K n N) (w185053 (Matrix.diagonal d) N) =
      Matrix.diagonal fun μ : (w096365 n N : Set (Fin n →₀ ℕ)) => ∏ i, d i ^ (μ : Fin n →₀ ℕ) i := by
    ext μ ν
    rw [LinearMap.toMatrix_apply, w052106, map_smul, Module.Basis.repr_self,
      Matrix.diagonal_apply, Finsupp.smul_apply, Finsupp.single_apply]
    by_cases h : μ = ν
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [← LinearMap.det_toMatrix (w537575 K n N), hM, Matrix.det_diagonal, Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Finset.sum_coe_sort (w096365 n N) fun μ => μ i

lemma w116140 (n N : ℕ) (i j : Fin n) :
    ∑ μ ∈ w096365 n N, μ i = ∑ μ ∈ w096365 n N, μ j := by
  have hmem : ∀ μ ∈ w096365 n N, Finsupp.equivMapDomain (Equiv.swap i j) μ ∈ w096365 n N := by
    intro μ hμ
    simp only [mem_finsuppAntidiag, subset_univ, and_true] at hμ ⊢
    rw [← hμ]
    exact Equiv.sum_comp (Equiv.swap i j).symm μ
  refine Finset.sum_nbij' (fun μ => Finsupp.equivMapDomain (Equiv.swap i j) μ)
    (fun μ => Finsupp.equivMapDomain (Equiv.swap i j) μ) hmem hmem ?_ ?_ ?_
  · intro μ _
    ext k
    simp [Finsupp.equivMapDomain_apply]
  · intro μ _
    ext k
    simp [Finsupp.equivMapDomain_apply]
  · intro μ _
    simp [Finsupp.equivMapDomain_apply]

lemma w932773 (n N : ℕ) (i : Fin n) :
    n * ∑ μ ∈ w096365 n N, μ i = N * #(w096365 n N) := by
  calc n * ∑ μ ∈ w096365 n N, μ i = ∑ j, ∑ μ ∈ w096365 n N, μ j := by
        simp [w116140 n N _ i]
    _ = ∑ μ ∈ w096365 n N, ∑ j, μ j := Finset.sum_comm
    _ = ∑ μ ∈ w096365 n N, N :=
        Finset.sum_congr rfl fun μ hμ => (mem_finsuppAntidiag.1 hμ).1
    _ = N * #(w096365 n N) := by simp [mul_comm]

theorem w705188 : w775386 := by
  intro K _ n N d
  have hD : Module.finrank K (homogeneousSubmodule (Fin n) K N) = #(w096365 n N) := by
    rw [Module.finrank_eq_card_basis (w537575 K n N)]
    simp
  rw [w416307, hD, ← Finset.prod_pow, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, mul_comm, w932773]

end w439130.w408040.w064542
