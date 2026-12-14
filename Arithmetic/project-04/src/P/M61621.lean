import P.M61363

noncomputable section

open Topology

namespace w439130.w772194.w438592.w564264.w949792

variable {n : ℕ}

theorem w274650 (f : MvPolynomial (Fin n) ℂ) (ξ : v506607 n) :
    AnalyticAt ℂ (fun ξ : v506607 n => MvPolynomial.eval ξ f) ξ := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.fun_add hq
  | mul_X p i hp =>
    have hi : AnalyticAt ℂ (fun ξ : v506607 n => ξ i) ξ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt ξ
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.fun_mul hi

theorem w221941 (S : Polynomial (MvPolynomial (Fin n) ℂ)) (p : v506607 n × ℂ) :
    AnalyticAt ℂ (w021680 S) p := by
  have h : w021680 S = fun p : v506607 n × ℂ =>
      ∑ i ∈ Finset.range (S.natDegree + 1), MvPolynomial.eval p.1 (S.coeff i) * p.2 ^ i := by
    funext p
    simp [w021680, Polynomial.eval₂_eq_sum_range]
  rw [h]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  exact ((w274650 (S.coeff i) p.1).comp analyticAt_fst).mul (analyticAt_snd.pow i)

private def w333387 : v506607 (n + 1) →L[ℂ] v506607 n × ℂ :=
  (ContinuousLinearMap.pi fun i : Fin n => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i.succ).prod
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) 0)

private theorem w401184 (q : v506607 (n + 1)) : w333387 q = (Fin.tail q, q 0) := rfl

theorem w605183 (f : MvPolynomial (Fin n) ℂ) (q : v506607 (n + 1)) :
    AnalyticAt ℂ (fun q : v506607 (n + 1) => MvPolynomial.eval (Fin.tail q) f) q := by
  have ht : AnalyticAt ℂ (fun q : v506607 (n + 1) => Fin.tail q) q :=
    (ContinuousLinearMap.pi fun i : Fin n =>
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i.succ).analyticAt q
  exact (w274650 f (Fin.tail q)).comp ht

theorem w810529 (S : Polynomial (MvPolynomial (Fin n) ℂ)) (q : v506607 (n + 1)) :
    AnalyticAt ℂ (fun q : v506607 (n + 1) => w021680 S (Fin.tail q, q 0)) q := by
  have h := (w221941 S (w333387 q)).comp (w333387.analyticAt q)
  simpa [Function.comp_def, w401184] using h

theorem w251145 (S : Polynomial (MvPolynomial (Fin n) ℂ)) (p : v506607 n × ℂ) :
    ContDiffAt ℂ 1 (w021680 S) p :=
  (w221941 S p).contDiffAt

theorem w673503 (Z : v748001 n) {ξ : v506607 n} {t : ℂ} (hΔ : MvPolynomial.eval ξ Z.w739387 ≠ 0)
    (ht : w021680 Z.eqn (ξ, t) = 0) : ∃ c : ℂ, c ≠ 0 ∧ HasDerivAt (fun s => w021680 Z.eqn (ξ, s)) c t := by
  set p := Z.eqn.map (MvPolynomial.eval ξ) with hp
  have he : ∀ s, w021680 Z.eqn (ξ, s) = p.eval s := fun s => by simp [w021680, hp, Polynomial.eval_map]
  refine ⟨p.derivative.eval t, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := Z.w096180
    intro h0
    have h1 := congrArg (fun r => Polynomial.eval₂ (MvPolynomial.eval ξ) t r) hab
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h1
    have h2 : Polynomial.eval₂ (MvPolynomial.eval ξ) t Z.eqn = 0 := ht
    have h3 : Polynomial.eval₂ (MvPolynomial.eval ξ) t (Polynomial.derivative Z.eqn) = p.derivative.eval t := by
      rw [hp, Polynomial.derivative_map, Polynomial.eval_map]
    rw [h2, h3, h0] at h1
    exact hΔ (by simpa using h1.symm)
  · have : (fun s => w021680 Z.eqn (ξ, s)) = fun s => p.eval s := funext he
    rw [this]
    exact p.hasDerivAt t

end w439130.w772194.w438592.w564264.w949792
