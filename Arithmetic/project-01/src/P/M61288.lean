import Mathlib
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology
namespace w675311.w776185.w864864
variable {N k : ℕ}
theorem w481299 {P : MvPolynomial (Fin N) ℂ} {e : ℕ} (h : P.IsHomogeneous e) (c : ℂ) (x : Fin N → ℂ) : eval (c • x) P = c ^ e * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α a => ?_
  have : ∑ i ∈ α.support, α i = e := by
    rw [← h (mem_support_iff.1 a)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem w537539 {P : MvPolynomial (Fin N) ℂ} {e : ℕ} (h : P.IsHomogeneous e) (c : ℂ) (x w : Fin N → ℂ) :
    ∑ i, eval (c • x) (pderiv i P) * (c • w) i = c ^ e * ∑ i, eval x (pderiv i P) * w i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases e with
  | zero => rw [totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 h), pderiv_C, map_zero, map_zero, zero_mul, zero_mul, mul_zero]
  | succ e =>
    rw [w481299 (h.pderiv (i := i)), Nat.add_sub_cancel, Pi.smul_apply, smul_eq_mul]
    ring
theorem w107538 {γ : ℂ → Fin N → ℂ} {w : Fin N → ℂ} (h : HasDerivAt γ w 0) (Q : MvPolynomial (Fin N) ℂ) :
    HasDerivAt (fun s => eval (γ s) Q) (∑ i, eval (γ 0) (pderiv i Q) * w i) 0 := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℂ) a
  | add p q a b => simpa only [map_add, add_mul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X p j a =>
    have := a.fun_mul (hasDerivAt_pi.1 h j)
    simp only [map_mul, eval_X]
    convert this using 1
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib, Pi.single_apply, apply_ite (eval (γ 0)), map_one, map_zero,
      mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
    rw [add_comm]
    exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => by ring)
theorem exp {P : MvPolynomial (Fin N) ℂ} {d : ℕ} (h : P.IsHomogeneous d) (x : Fin N → ℂ) :
    eval x P = ∑ α ∈ Finset.finsuppAntidiag Finset.univ d, P.coeff α * eval x (monomial α (1 : ℂ)) := by
  conv_lhs => rw [P.as_sum, map_sum]
  rw [← Finset.sum_subset (s₁ := P.support) (fun α a => Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩) fun α _ a => by rw [notMem_support_iff.1 a, zero_mul]]
  · exact Finset.sum_congr rfl fun α _ => by rw [eval_monomial, eval_monomial, one_mul]
  · rw [← h (mem_support_iff.1 a)]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype]
theorem hom (d : ℕ) (c : (Fin N →₀ ℕ) → ℂ) : (∑ α ∈ Finset.finsuppAntidiag Finset.univ d, monomial α (c α) : MvPolynomial (Fin N) ℂ).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun α a => isHomogeneous_monomial _ (by
    have := (Finset.mem_finsuppAntidiag.1 a).1
    rwa [Finsupp.degree_eq_sum])
theorem w002935 {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {d : ℕ} {G : (Fin k → ℂ) → MvPolynomial (Fin N) ℂ} {P : V × (Fin k → ℂ) → Fin N → ℂ} {y : V} {t : Fin k → ℂ}
    (hG : ∀ᶠ s in 𝓝 t, (G s).IsHomogeneous d) (hc : ∀ α, DifferentiableAt ℂ (fun s => (G s).coeff α) t) (hP : DifferentiableAt ℂ P (y, t))
    (z : ∀ᶠ q in 𝓝 (y, t), eval (P q) (G q.2) = 0) (v : Fin k → ℂ) : ∑ i, eval (P (y, t)) (pderiv i (G t)) * fderiv ℂ P (y, t) (0, v) i +
      eval (P (y, t)) (∑ α ∈ Finset.finsuppAntidiag Finset.univ d, monomial α (fderiv ℂ (fun s => (G s).coeff α) t v)) = 0 := by
  have l : HasDerivAt (fun s : ℂ => t + s • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add t
  have e : t = t + (0 : ℂ) • v := by simp
  have l' : HasDerivAt (fun s : ℂ => (y, t + s • v)) (0, v) 0 := (hasDerivAt_const _ y).prodMk l
  have g : HasDerivAt (fun s : ℂ => P (y, t + s • v)) (fderiv ℂ P (y, t) (0, v)) 0 := hP.hasFDerivAt.comp_hasDerivAt_of_eq 0 l' (congrArg _ e)
  have a : ∀ α, HasDerivAt (fun s : ℂ => (G (t + s • v)).coeff α - (G t).coeff α) (fderiv ℂ (fun s => (G s).coeff α) t v) 0 := fun α =>
    ((hc α).hasFDerivAt.comp_hasDerivAt_of_eq 0 l e).sub_const _
  have F := (w107538 g (G t)).fun_add (HasDerivAt.fun_sum (u := Finset.finsuppAntidiag Finset.univ d) fun α _ => (a α).fun_mul (w107538 g (monomial α 1)))
  have t1 : Tendsto (fun s : ℂ => t + s • v) (𝓝 0) (𝓝 t) := by simpa using l.continuousAt.tendsto
  have t2 : Tendsto (fun s : ℂ => (y, t + s • v)) (𝓝 0) (𝓝 (y, t)) := tendsto_const_nhds.prodMk_nhds t1
  have := F.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (by
    filter_upwards [t1.eventually hG, t2.eventually z] with s p q
    rw [exp p] at q
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [q, ← exp hG.self_of_nhds, zero_sub, add_neg_cancel]))
  simpa only [← e, sub_self, zero_mul, add_zero, map_sum, eval_monomial, one_mul] using this
end w675311.w776185.w864864
