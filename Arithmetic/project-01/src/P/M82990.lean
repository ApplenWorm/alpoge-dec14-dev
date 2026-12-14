import P.M94713

set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology ContinuousLinearMap
open scoped ContDiff
namespace w675311

theorem w979360.w107538 {N : ℕ} (P : MvPolynomial (Fin N) ℂ) (x : Fin N → ℂ) :
    HasFDerivAt (fun y => eval y P) (∑ i, eval x (pderiv i P) • (proj i : (Fin N → ℂ) →L[ℂ] ℂ)) x := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const a x
  | add p q hp hq => simpa [add_smul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    refine (hp.fun_mul (hasFDerivAt_apply i x)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [add_apply, smul_apply, sum_apply, proj_apply, smul_eq_mul, Derivation.leibniz, map_add, map_mul, eval_X, pderiv_X, Pi.single_apply,
      map_zero, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, apply_ite (eval x), Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]

theorem w559415 : w289150 := by
  intro N c G κ x h0 hm
  obtain ⟨L, hL⟩ : ∃ L : (Fin c → ℂ) →L[ℂ] Fin N → ℂ, ∀ t, L t = ∑ j, Pi.single (κ j) (t j) :=
    ⟨∑ j, single ℂ (fun _ => ℂ) (κ j) ∘L proj j, fun t => by simp⟩
  obtain ⟨F, hF⟩ : ∃ F : (Fin N → ℂ) × (Fin c → ℂ) → Fin c → ℂ, F = fun p i => eval (p.1 + L p.2) (G i) := ⟨_, rfl⟩
  have cd : ContDiffAt ℂ ω F (x, 0) := by
    rw [hF]
    exact (analyticAt_pi_iff.2 fun i => (AnalyticOnNhd.eval_mvPolynomial (G i) _ trivial).comp (f := fun p : (Fin N → ℂ) × (Fin c → ℂ) => p.1 + L p.2)
      (analyticAt_fst.add ((L.analyticAt _).comp analyticAt_snd))).contDiffAt
  have n0 : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have w136914 : (fderiv ℂ F (x, 0) ∘L inr ℂ (Fin N → ℂ) (Fin c → ℂ)).IsInvertible := by
    have h1 : HasFDerivAt (fun t => F (x, t)) (fderiv ℂ F (x, 0) ∘L inr ℂ (Fin N → ℂ) (Fin c → ℂ)) 0 :=
      (cd.differentiableAt n0).hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right x 0)
    have h2 : HasFDerivAt (fun t => F (x, t)) (pi fun i => (∑ k, eval (x + L 0) (pderiv k (G i)) • (proj k : (Fin N → ℂ) →L[ℂ] ℂ)) ∘L L) 0 := by
      rw [hF]
      exact hasFDerivAt_pi.2 fun i => (w979360.w107538 (G i) (x + L 0)).comp (f := fun t => x + L t) 0 (L.hasFDerivAt.const_add x)
    rw [h1.unique h2, map_zero, add_zero]
    have inv : ∀ A : (Fin c → ℂ) →L[ℂ] Fin c → ℂ, (∀ t, A t = 0 → t = 0) → A.IsInvertible := fun A h =>
      ⟨(LinearEquiv.ofInjectiveEndo A.toLinearMap ((injective_iff_map_eq_zero _).2 h)).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩
    refine inv _ fun t ht => ?_
    rw [v015178, RingHom.map_det] at hm
    refine Matrix.eq_zero_of_mulVec_eq_zero hm (funext fun i => Eq.trans ?_ (congrFun ht i))
    change ∑ j, eval x (pderiv (κ j) (G i)) * t j = (∑ k, eval x (pderiv k (G i)) • (proj k : (Fin N → ℂ) →L[ℂ] ℂ)) (L t)
    rw [hL, map_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [Pi.single_apply]
  have w085608 : ∀ y, F (y, 0) = fun i => eval y (G i) := fun y => by simp [hF]
  refine ⟨fun y => y + L (cd.implicitFunction n0 w136914 y), analyticAt_id.add ((L.analyticAt _).comp (cd.contDiffAt_implicitFunction n0 w136914).analyticAt), ?_⟩
  filter_upwards [cd.eventually_apply_implicitFunction n0 w136914,
    (Continuous.prodMk_left (0 : Fin c → ℂ)).continuousAt.eventually (cd.eventually_apply_eq_iff_implicitFunction n0 w136914)] with y a b
  refine ⟨fun i => ?_, fun i hi => ?_, fun h => ?_⟩
  · rw [w085608] at a
    exact ((congrFun (congrFun hF (y, _)) i).symm.trans (congrFun a i)).trans (h0 i)
  · rw [Pi.add_apply, hL, Finset.sum_apply, Finset.sum_eq_zero fun j _ => Pi.single_eq_of_ne (fun e => hi ⟨j, e.symm⟩) _, add_zero]
  · rw [b.1 (by rw [w085608, w085608]; exact funext fun i => (h i).trans (h0 i).symm), map_zero, add_zero]

end w675311
