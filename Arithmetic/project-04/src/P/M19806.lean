import P.M29184

noncomputable section

open Filter Topology

namespace w439130.w772194.w503190

variable {N : ℕ}

private theorem w370236 (p : MvPolynomial (Fin N) ℂ) (y : v506607 N) :
    HasStrictFDerivAt (fun z : v506607 N => MvPolynomial.eval z p)
      (∑ i, MvPolynomial.eval y (MvPolynomial.pderiv i p) •
        (ContinuousLinearMap.proj i : v506607 N →L[ℂ] ℂ)) y := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasStrictFDerivAt_const (𝕜 := ℂ) a y
  | add p q hp hq =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    have hX : HasStrictFDerivAt (fun z : v506607 N => z i) (ContinuousLinearMap.proj i : v506607 N →L[ℂ] ℂ) y :=
      (ContinuousLinearMap.proj i : v506607 N →L[ℂ] ℂ).hasStrictFDerivAt
    convert hp.mul hX using 1
    · funext z; simp
    · ext v
      simp [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, Finset.mul_sum, mul_comm]
      simp only [apply_ite (MvPolynomial.eval y), map_zero, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact congrArg _ (Finset.sum_congr rfl fun x _ => by ring)

theorem w028205 (p : MvPolynomial (Fin N) ℂ) (y : v506607 N) :
    ∃ L : v506607 N →L[ℂ] ℂ, HasStrictFDerivAt (fun z : v506607 N => MvPolynomial.eval z p) L y ∧
      ∀ v, L v = w466165 p y ⬝ᵥ v := by
  refine ⟨_, w370236 p y, fun v => ?_⟩
  simp [w466165, dotProduct]

theorem w274650 (p : MvPolynomial (Fin N) ℂ) (y : v506607 N) :
    AnalyticAt ℂ (fun z : v506607 N => MvPolynomial.eval z p) y :=
  AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (v506607 N)) p y (Set.mem_univ y)

theorem v565175 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (c : ℂ) (y : v506607 N) :
    MvPolynomial.eval (c • y) p = c ^ d * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have w795580 := hp (MvPolynomial.mem_support_iff.mp hs)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : ∑ i, s i = d := by
    rw [← w795580]; simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  rw [this]; ring

theorem w562314 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (c : ℂ) (y : v506607 N) :
    w466165 p (c • y) = c ^ (d - 1) • w466165 p y := by
  funext i
  simp only [w466165, Pi.smul_apply, smul_eq_mul]
  exact v565175 hp.pderiv c y

theorem w956447 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (y : v506607 N) :
    w466165 p y ⬝ᵥ y = d * MvPolynomial.eval y p := by
  have h := congrArg (MvPolynomial.eval y) hp.sum_X_mul_pderiv
  simp only [map_sum, map_mul, MvPolynomial.eval_X, nsmul_eq_mul, map_natCast] at h
  rw [← h]
  simp [w466165, dotProduct, mul_comm]

end w439130.w772194.w503190
