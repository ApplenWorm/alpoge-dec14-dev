module
public import P.M36190

noncomputable section
namespace w439130.w611278.w960669.w827218
open MvPolynomial Finset

private theorem w452305 {K : Type} [Field K] {m : ℕ} (a : Fin m → K) (e : ℕ)
    (P : MvPolynomial (Fin m) ℤ) : aeval (fun j => Polynomial.monomial 1 (a j)) (homogeneousComponent e P) =
      Polynomial.monomial e ((aeval (fun j => Polynomial.monomial 1 (a j)) P).coeff e) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, Polynomial.coeff_add, hP, hQ]
  | monomial d r =>
    have h : aeval (fun j => Polynomial.monomial 1 (a j)) (monomial d r) =
        Polynomial.monomial d.degree (r * ∏ j, a j ^ d j) := by
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Finsupp.degree_eq_sum]
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, mul_pow, pow_one, prod_mul_distrib, prod_pow_eq_pow_sum, map_mul,
        map_prod, map_pow, mul_assoc, eq_intCast, map_intCast]
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial r rfl)]
    split_ifs with k
    · rw [h, k, Polynomial.coeff_monomial_same]
    · rw [h, map_zero, Polynomial.coeff_monomial_of_ne _ k, map_zero]

public theorem w322050 : w034100 := by
  intro K L _ _ _ T hT m wt a b F hF h
  let ψ := (aeval (R := ℤ) fun j => Polynomial.monomial 1 (a j)).toRingHom
  have key : ∀ P : Polynomial (MvPolynomial (Fin m) ℤ), P.eval₂ ψ (Polynomial.monomial wt b) = 0 ↔ F ∣ P := fun P => by
    rw [← h, ← map_eq_zero_iff (Polynomial.aeval T).toRingHom (transcendental_iff_injective.1 hT), Polynomial.hom_eval₂]
    congr! 2
    · exact MvPolynomial.ringHom_ext (fun r => by simp) fun j => by simp [ψ, mul_comm]
    · simp [mul_comm]
  let F' := ∑ i ∈ range (F.natDegree + 1), Polynomial.monomial i (homogeneousComponent ((F.natDegree - i) * wt) (F.coeff i))
  have co : ∀ i, F'.coeff i =
      if i < F.natDegree + 1 then homogeneousComponent ((F.natDegree - i) * wt) (F.coeff i) else 0 := fun i => by
    simp [F', Polynomial.coeff_monomial]
  have deg : F'.natDegree ≤ F.natDegree := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    rw [co, if_neg (by omega)]
  have dvd : F ∣ F' := by
    have h₀ := congrArg (fun q => Polynomial.monomial (F.natDegree * wt) (q.coeff (F.natDegree * wt))) ((key F).2 dvd_rfl)
    simp only [Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff, map_sum, Polynomial.coeff_zero, map_zero] at h₀
    rw [← key, Polynomial.eval₂_finsetSum, ← h₀]
    refine sum_congr rfl fun i hi => ?_
    have e : F.natDegree * wt = (F.natDegree - i) * wt + wt * i := by
      rw [mul_comm wt, ← add_mul, Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.1 hi))]
    rw [Polynomial.eval₂_monomial, Polynomial.monomial_pow, e, Polynomial.coeff_mul_monomial,
      ← Polynomial.monomial_mul_monomial]
    exact congrArg (· * _) (w452305 a _ _)
  have eq : F' = F := Polynomial.eq_of_monic_of_dvd_of_natDegree_le hF
    (Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ deg (by simp [co, hF.coeff_natDegree])) dvd deg
  intro i hi
  have := co i
  rw [eq, if_pos (by omega)] at this
  exact this ▸ homogeneousComponent_isHomogeneous _ _

end w439130.w611278.w960669.w827218
