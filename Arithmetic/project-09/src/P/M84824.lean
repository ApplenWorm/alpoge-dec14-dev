import P.M49901
import P.M16563

open MvPolynomial

namespace w439130.w772194.w084838

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w302445 {σ τ : Type} (φ : σ → MvPolynomial τ k) (j : ℕ)
    (hφ : ∀ i, (φ i).totalDegree ≤ j)
    (p : MvPolynomial σ k) : (aeval φ p).totalDegree ≤ j * p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ s.support, (φ i ^ s i).totalDegree ≤ ∑ i ∈ s.support, j * s i :=
        Finset.sum_le_sum fun i _ =>
          (totalDegree_pow _ _).trans (by rw [mul_comm j]; exact Nat.mul_le_mul_left _ (hφ i))
    _ = j * (s.sum fun _ e => e) := by rw [Finsupp.sum, Finset.mul_sum]
    _ ≤ j * p.totalDegree := Nat.mul_le_mul_left _ (le_totalDegree hs)

theorem w493288 {n j : ℕ} (ξ : Fin n → K) (w : K) (hξ : AlgebraicIndependent k ξ)
    (h : w685947 k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ j) w) :
    ∃ Q : Polynomial (MvPolynomial (Fin n) k),
      Q.Monic ∧ Irreducible Q ∧ w492717 ξ w Q = 0 ∧ v992012 j Q := by
  obtain ⟨d, H, hd, hH, heq⟩ := h.w854409
  set φ : Fin (n + 1) → MvPolynomial (Fin n) k := Fin.cons 1 fun i => X i ^ j with w121837
  have hφ : ∀ i, (φ i).totalDegree ≤ j := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [φ]
    · simp [φ, totalDegree_X_pow]
  set c : ℕ → MvPolynomial (Fin n) k := fun r => aeval φ (H r) with w839225
  set A : Polynomial (MvPolynomial (Fin n) k) :=
    Polynomial.X ^ d + ∑ r ∈ Finset.range d, Polynomial.C (c r) * Polynomial.X ^ r with w948971
  have hlt : (∑ r ∈ Finset.range d, Polynomial.C (c r) * Polynomial.X ^ r).degree <
      (d : WithBot ℕ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun r => Polynomial.C (c r) * Polynomial.X ^ r)]
    exact Polynomial.degree_sum_fin_lt _
  have hA : A.Monic := Polynomial.monic_X_pow_add hlt
  have w057948 : A.natDegree = d := by
    rw [w948971, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.natDegree_X_pow]
  have w563613 : v992012 j A := by
    intro r
    rw [w057948]
    simp only [A, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h1 h2 h2
    · omega
    · simp
    · rw [zero_add]
      exact (w302445 φ j hφ _).trans (Nat.mul_le_mul_left _ (hH r).totalDegree_le)
    · simp
  let _ : Algebra (MvPolynomial (Fin n) k) K := (aeval ξ).toRingHom.toAlgebra
  have w428092 : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p := fun _ => rfl
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) k) K) := hξ
  have hg : (fun i => aeval ξ (φ i)) = fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ j := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [φ]
  have hcomp : ∀ p : MvPolynomial (Fin (n + 1)) k,
      aeval ξ (aeval φ p) = aeval (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ j) p := by
    intro p
    rw [← hg]
    change ((aeval ξ).comp (aeval φ)) p = _
    rw [comp_aeval]
  have w088162 : Polynomial.aeval w A = 0 := by
    simp only [A, map_add, map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, w428092,
      c, hcomp]
    exact heq
  have hint : IsIntegral (MvPolynomial (Fin n) k) w := ⟨A, hA, by rwa [← Polynomial.aeval_def]⟩
  have : Module.IsTorsionFree (MvPolynomial (Fin n) k) K :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  obtain ⟨B, hAB⟩ := minpoly.isIntegrallyClosed_dvd hint w088162
  have hQ := minpoly.monic hint
  have hB : B.Monic := hQ.of_mul_monic_left (hAB ▸ hA)
  refine ⟨minpoly _ w, hQ, minpoly.irreducible hint, minpoly.aeval _ w, ?_⟩
  exact w428217 hQ hB (hAB ▸ w563613)

end w439130.w772194.w084838
