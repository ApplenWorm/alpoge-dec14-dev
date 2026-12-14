import Mathlib

set_option autoImplicit false

noncomputable section

open Filter hiding map
open MvPolynomial Topology Asymptotics

namespace w675311.v511044

variable {N : ℕ} {x : Fin N → ℂ}

theorem w377413 (r : ℕ) : ∀ P : Polynomial ℂ, (fun t => P.eval t) =O[𝓝[≠] 0] (fun t : ℂ => t ^ r) → Polynomial.X ^ r ∣ P := by
  induction r with
  | zero => exact fun P _ => by simp
  | succ r ih =>
    intro P h
    have h0 : P.eval 0 = 0 := tendsto_nhds_unique ((P.continuous.tendsto 0).mono_left nhdsWithin_le_nhds)
      (h.trans_tendsto (((continuous_pow (r + 1)).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds))
    obtain ⟨Q, rfl⟩ := Polynomial.X_dvd_iff.2 ((Polynomial.coeff_zero_eq_eval_zero P).trans h0)
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih Q ((h.mul (isBigO_refl (fun t : ℂ => t⁻¹) _)).congr' ?_ ?_)) <;>
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    · rw [Polynomial.eval_mul, Polynomial.eval_X, mul_comm t, mul_inv_cancel_right₀ ht]
    · rw [pow_succ, mul_inv_cancel_right₀ ht]

theorem v164489 {r : ℕ} (q : MvPolynomial (Fin N) ℂ) (d : ∀ α ∈ q.support, α.degree < r + 1)
    (h : ∀ v : Fin N → ℂ, (fun t : ℂ => eval (t • v) q) =O[𝓝 0] fun t : ℂ => t ^ (r + 1)) : q = 0 := by
  refine MvPolynomial.funext fun v => ?_
  obtain ⟨P, w237790, e⟩ : ∃ P : Polynomial ℂ, P.natDegree ≤ r ∧ ∀ t, P.eval t = eval (t • v) q := by
    refine ⟨∑ α ∈ q.support, Polynomial.monomial α.degree (q.coeff α * ∏ i, v i ^ α i), Polynomial.natDegree_sum_le_of_forall_le _ _ fun α m =>
      (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ (d α m)), fun t => ?_⟩
    rw [Polynomial.eval_finsetSum, eval_eq']
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [Polynomial.eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
    ring
  have z := Polynomial.eq_zero_of_dvd_of_natDegree_lt (w377413 (r + 1) P (by
    simp only [e]
    exact (h v).mono nhdsWithin_le_nhds)) (by rw [Polynomial.natDegree_X_pow]; omega)
  rw [← one_smul ℂ v, ← e, z, Polynomial.eval_zero, map_zero]

theorem v832321 (p : MvPolynomial (Fin N) ℂ) : (fun z => eval z p) =O[𝓝 x] fun _ => (1 : ℝ) := (p.continuous_eval.tendsto x).isBigO_one ℝ

theorem w221063 (r : ℕ) : ∀ m ∈ RingHom.ker (eval x) ^ r, (fun z => eval z m) =O[𝓝 x] fun z => ‖z - x‖ ^ r := by
  induction r with
  | zero => exact fun m _ => by simpa using v832321 m
  | succ r ih =>
    intro m hm
    rw [pow_succ] at hm
    refine Submodule.mul_induction_on hm (fun a ha b hb => ?_) fun a b ha hb => by simpa only [map_add] using ha.add hb
    have h1 := (AnalyticOnNhd.eval_mvPolynomial (𝕜 := ℂ) b x trivial).differentiableAt.isBigO_sub.norm_right
    simp only [show eval x b = 0 from hb, sub_zero] at h1
    simpa only [map_mul, pow_succ] using (ih a ha).mul h1

theorem v930599 {k : ℕ} (s : ContinuousMultilinearMap ℂ (fun _ : Fin k => Fin N → ℂ) ℂ) (w : Fin N → ℂ) :
    s (fun _ => w) = ∑ ρ : Fin k → Fin N, (∏ j, w (ρ j)) * s fun j => Pi.single (ρ j) 1 := by
  have e : w = ∑ i, w i • (Pi.single i 1 : Fin N → ℂ) := pi_eq_sum_univ' w
  exact (congrArg (fun u => s fun _ => u) e).trans ((s.map_sum fun (_ : Fin k) (i : Fin N) => w i • (Pi.single i 1 : Fin N → ℂ)).trans
    (Finset.sum_congr rfl fun ρ _ => s.map_smul_univ (fun j => w (ρ j)) fun j => Pi.single (ρ j) 1))

theorem v393700 {y : (Fin N → ℂ) → ℂ} (hy : AnalyticAt ℂ y x) (r : ℕ) :
    ∃ p : MvPolynomial (Fin N) ℂ, (fun z => y z - eval z p) =O[𝓝 x] fun z => ‖z - x‖ ^ r := by
  obtain ⟨s, hs⟩ := hy
  refine ⟨∑ k ∈ Finset.range r, ∑ ρ : Fin k → Fin N, (∏ j, (X (ρ j) - C (x (ρ j)))) * C (s k fun j => Pi.single (ρ j) 1), ?_⟩
  refine ((hs.isBigO_sub_partialSum_pow r).comp_tendsto ((continuous_sub_right x).tendsto' x 0 (sub_self x))).congr_left fun z => ?_
  show y (x + (z - x)) - ∑ k ∈ Finset.range r, s k (fun _ => z - x) = _
  rw [add_sub_cancel, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  refine (v930599 (s k) (z - x)).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp only [map_mul, map_prod, map_sub, eval_X, eval_C, Pi.sub_apply]

theorem w854533 {c r : ℕ} {G : Fin c → MvPolynomial (Fin N) ℂ} {κ : Fin c → Fin N} {f g p q : MvPolynomial (Fin N) ℂ} {y : (Fin N → ℂ) → ℂ}
    {σ : (Fin N → ℂ) → Fin N → ℂ} (hσ : AnalyticAt ℂ σ x) (w103275 : σ x = x)
    (h1 : ∀ᶠ z in 𝓝 x, (∀ i, eval (σ z) (G i) = 0) ∧ ∀ i, i ∉ Set.range κ → σ z i = z i)
    (h2 : ∀ᶠ z in 𝓝 x, (∀ i, eval z (G i) = 0) → eval z f = eval z g * y z)
    (hp : (fun z => y z - eval z p) =O[𝓝 x] fun z => ‖z - x‖ ^ (r + 1)) (hq : ∀ α ∈ q.support, α.degree < r + 1 ∧ ∀ i, α (κ i) = 0)
    (hm : f - g * p - aeval (fun i => X i - C (x i)) q ∈ Ideal.span (Set.range G) ⊔ RingHom.ker (eval x) ^ (r + 1)) : q = 0 := by
  obtain ⟨a, ha, m, hm, e⟩ := Submodule.mem_sup.1 hm
  refine v164489 q (fun α h => (hq α h).1) fun v => ?_
  have l : Tendsto (fun t : ℂ => x + t • v) (𝓝 0) (𝓝 x) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have l' : Tendsto (fun t : ℂ => σ (x + t • v)) (𝓝 0) (𝓝 x) := (w103275 ▸ hσ.continuousAt.tendsto :).comp l
  have o : (fun t : ℂ => ‖σ (x + t • v) - x‖) =O[𝓝 0] fun t : ℂ => t := by
    have := hσ.differentiableAt.isBigO_sub.comp_tendsto l
    rw [w103275] at this
    refine (this.trans (IsBigO.of_bound ‖v‖ (.of_forall fun t => ?_))).norm_left
    simp [norm_smul, mul_comm]
  have w : (fun z => eval z g * (y z - eval z p) - eval z m) =O[𝓝 x] fun z => ‖z - x‖ ^ (r + 1) :=
    (((v832321 g).mul hp).congr_right fun _ => one_mul _).sub (w221063 _ m hm)
  refine ((w.comp_tendsto l').trans (o.pow _)).congr' ?_ EventuallyEq.rfl
  filter_upwards [l.eventually h1, l'.eventually h2] with t u u'
  have a0 : eval (σ (x + t • v)) a = 0 := (show Ideal.span (Set.range G) ≤ RingHom.ker (eval (σ (x + t • v))) from
    Ideal.span_le.2 (Set.range_subset_iff.2 u.1)) ha
  have e1 : eval (σ (x + t • v)) (aeval (fun i => X i - C (x i)) q) = eval (t • v) q := by
    refine (comp_aeval_apply _ (aeval (σ (x + t • v))) q).trans (eval₂Hom_congr' rfl (fun i hi _ => ?_) rfl)
    obtain ⟨α, mα, w430405⟩ := (mem_vars_iff_mem_support i).1 hi
    rw [map_sub, aeval_X, aeval_C, u.2 i fun ⟨j, hj⟩ => Finsupp.mem_support_iff.1 w430405 (hj ▸ (hq α mα).2 j)]
    exact add_sub_cancel_left _ _
  have e2 := congrArg (eval (σ (x + t • v))) e
  rw [map_add, map_sub, map_sub, map_mul, a0, e1, u' u.1] at e2
  show eval _ g * (y _ - eval _ p) - eval _ m = _
  linear_combination -e2

end w675311.v511044
