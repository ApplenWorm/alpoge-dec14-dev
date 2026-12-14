import P.M07519

set_option autoImplicit false
noncomputable section
namespace w581521.w964983.v715206
open Filter Topology MvPolynomial
variable {σ Y : Type} {m : ℕ}

theorem w308310 [Fintype σ] {d : MvPolynomial σ ℂ} (h : d ≠ 0) (w : σ → ℂ) : w ∈ closure {w | eval w d ≠ 0} :=
  mem_closure_iff_frequently.2 fun e => h (MvPolynomial.funext fun x => ((AnalyticOnNhd.eval_mvPolynomial d
    ).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial (e.mono fun _ => not_not.1)
      (Set.mem_univ x)).trans (map_zero _).symm)

theorem v177035 [Fintype σ] {a b d : MvPolynomial σ ℂ} (a0 : a ≠ 0) (d0 : d ≠ 0) {B : (σ → ℂ) → ℝ} (c : Continuous B)
    (h : ∀ w, eval w (a * d) ≠ 0 → ‖eval w b‖ ≤ B w * ‖eval w a‖) : a ∣ b := by
  obtain ⟨a, b, g, r, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors a a0 b
  obtain ⟨n, hn⟩ : b ∈ (Ideal.span {a}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), zeroLocus_span]
    intro w hw
    have := ContinuousWithinAt.closure_le (w308310 (mul_ne_zero a0 d0) w) (continuous_eval b).norm.continuousWithinAt
      (c.mul (continuous_eval a).norm).continuousWithinAt fun x hx => by
        have := h x hx
        rw [map_mul, map_mul, norm_mul, norm_mul, mul_left_comm] at this
        exact le_of_mul_le_mul_left this (norm_pos_iff.2 fun e => hx (by simp [e]))
    rwa [Pi.mul_apply, show eval w a = 0 from hw a rfl, norm_zero, mul_zero, norm_le_zero_iff] at this
  exact mul_dvd_mul_left g (r.pow_right dvd_rfl (Ideal.mem_span_singleton.1 hn)).dvd

theorem w760421 (sp : w810138.F.w701412) {B : Type} [CommRing B] [IsDomain B] [Algebra (MvPolynomial (Fin m) ℂ) B]
    [Algebra.FiniteType (MvPolynomial (Fin m) ℂ) B] (i : Function.Injective (algebraMap (MvPolynomial (Fin m) ℂ) B))
    {x h : B} (h0 : h ≠ 0) {β : (Fin m → ℂ) → ℝ} (c : Continuous β)
    (H : ∀ (ψ : B →+* ℂ) w, (∀ a, ψ (algebraMap _ B a) = eval w a) → ψ h ≠ 0 → ‖ψ x‖ ≤ β w) :
    IsIntegral (MvPolynomial (Fin m) ℂ) x := by
  classical
  have := Algebra.FiniteType.of_restrictScalars_finiteType (MvPolynomial (Fin m) ℂ)
    (Polynomial.aeval (R := MvPolynomial (Fin m) ℂ) x).range B
  obtain ⟨⟨_, g, rfl⟩, w586492, E⟩ := sp (Polynomial.aeval (R := MvPolynomial (Fin m) ℂ) x).range B Subtype.val_injective h h0
  have key : ∀ w τ, (∀ F, Polynomial.aeval x F = 0 → Polynomial.eval₂RingHom (eval w) τ F = 0) →
      Polynomial.eval₂RingHom (eval w) τ g ≠ 0 → ‖τ‖ ≤ β w := fun w τ k n => by
    have l := (Polynomial.aeval (R := MvPolynomial (Fin m) ℂ) x).rangeRestrict.toRingHom.liftOfSurjective_comp_apply
      (AlgHom.rangeRestrict_surjective _) ⟨Polynomial.eval₂RingHom (eval w) τ, fun F e => k F (Subtype.ext_iff.1 e)⟩
    obtain ⟨ψ, p, q⟩ := E ℂ _ ((l g).trans_ne n)
    replace q : ∀ F, ψ (Polynomial.aeval x F) = Polynomial.eval₂RingHom (eval w) τ F := fun F => (q ⟨_, F, rfl⟩).trans (l F)
    simpa [show ψ x = τ by simpa using q Polynomial.X] using H ψ w (fun a => by simpa using q (Polynomial.C a)) p
  have al : ∃ n, ∃ Q : Polynomial (MvPolynomial (Fin m) ℂ), Q ≠ 0 ∧ Polynomial.aeval x Q = 0 ∧ Q.natDegree = n := by
    by_contra! t
    obtain ⟨w, hw⟩ := closure_nonempty_iff.1 ⟨0, w308310 (Polynomial.leadingCoeff_ne_zero.2 fun e : g = 0 =>
      w586492 (Subtype.ext (e ▸ map_zero _))) 0⟩
    refine hw ((Polynomial.coeff_map _ _).symm.trans ?_)
    rw [(g.map (eval w)).eq_zero_of_infinite_isRoot (Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => ((⌈β w⌉₊ + n + 1 : ℕ) : ℂ)) (fun a b e => by simpa using e) fun n => by_contra fun r => by
        have := key w _ (fun F e => by rw [by_contra fun n => t _ F n e rfl, map_zero]) fun e =>
          r ((Polynomial.eval_map _ _).trans e)
        rw [Complex.norm_natCast] at this
        exact absurd (Nat.cast_le.1 (this.trans (Nat.le_ceil _))) (by omega)), Polynomial.coeff_zero]
  obtain ⟨Q, q0, w087246, w105579⟩ := Nat.find_spec al
  have a0 := Polynomial.leadingCoeff_ne_zero.2 q0
  have := Algebra.isAlgebraic_adjoin_singleton_iff.2 (⟨Q, q0, w087246⟩ : IsAlgebraic _ x)
  rw [Algebra.adjoin_singleton_eq_range_aeval, Subalgebra.isAlgebraic_iff] at this
  obtain ⟨d, d0, ⟨_, G, rfl⟩, e⟩ := (this.isAlgebraic _).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero w586492)
  obtain ⟨P, hP⟩ := (Polynomial.C_dvd_iff_dvd_coeff _ Q).2 fun k => v177035 a0 d0
    (((c.max continuous_one).pow Q.natDegree).mul_const (Q.natDegree.choose (Q.natDegree / 2))) fun w hw => by
      rw [map_mul, mul_ne_zero_iff] at hw
      have n : Q.map (eval w) ≠ 0 := fun e => hw.1 ((Polynomial.coeff_map _ _).symm.trans (by rw [e]; rfl))
      have := Polynomial.coeff_bdd_of_roots_le (RingHom.id ℂ) (Polynomial.monic_mul_leadingCoeff_inv n)
        (IsAlgClosed.splits _) ((Polynomial.natDegree_mul_C_le _ _).trans Polynomial.natDegree_map_le) (B := β w)
        (fun τ r => by
          rw [Polynomial.map_id, mul_comm, Polynomial.roots_C_mul _ (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.2 n)),
            Polynomial.mem_roots n, Polynomial.IsRoot, Polynomial.eval_map] at r
          have k : ∀ n F, F.natDegree = n → Polynomial.aeval x F = 0 → Polynomial.eval₂RingHom (eval w) τ F = 0 :=
            fun n => n.strong_induction_on fun n ih F e z => by_contra fun u => by
              have w042989 : F ≠ 0 := fun e => u (e ▸ map_zero _)
              have le := w105579.trans_le (Nat.find_min' al ⟨F, w042989, z, rfl⟩)
              have := ih _ (e ▸ Polynomial.natDegree_cancelLeads_lt_of_natDegree_le_natDegree le (Nat.pos_of_ne_zero
                fun e => w042989 (by
                  rw [Polynomial.eq_C_of_natDegree_eq_zero e, Polynomial.aeval_C, map_eq_zero_iff _ i] at z
                  rw [Polynomial.eq_C_of_natDegree_eq_zero e, z, map_zero]))) _ rfl (by
                simp only [Polynomial.cancelLeads, map_sub, map_mul, z, w087246, mul_zero, sub_zero])
              rw [Polynomial.cancelLeads, Nat.sub_eq_zero_of_le le, pow_zero, mul_one, map_sub, map_mul, map_mul _ _ Q,
                show Polynomial.eval₂RingHom _ τ Q = 0 from r, mul_zero, sub_zero] at this
              exact mul_ne_zero ((Polynomial.eval₂_C _ _).trans_ne hw.1) u this
          refine key w τ (k _ · rfl) fun u => hw.2 ?_
          have := k _ (Polynomial.C d - g * G) rfl (by
            rw [map_sub, map_mul, Polynomial.aeval_C, sub_eq_zero]; exact Subtype.ext_iff.1 e)
          rw [map_sub, map_mul, u, zero_mul, sub_zero] at this
          exact (Polynomial.eval₂_C _ _).symm.trans this) k
      rwa [Polynomial.map_id, Polynomial.coeff_mul_C, Polynomial.coeff_map,
        Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hw.1, norm_mul, norm_inv,
        mul_inv_le_iff₀ (norm_pos_iff.2 hw.1)] at this
  refine ⟨P, mul_left_cancel₀ a0 ?_, ?_⟩
  · conv_rhs => rw [mul_one, hP, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  · rw [hP, map_mul, Polynomial.aeval_C, mul_eq_zero, map_eq_zero_iff _ i] at w087246
    exact w087246.resolve_left a0

theorem w861927 {B : Type} [CommRing B] [Algebra ℂ B] (η : σ → B) (k : ℕ) :
    (homogeneousSubmodule σ ℂ k).map (aeval η).toLinearMap = Submodule.span ℂ (Set.range η) ^ k := by
  rw [← homogeneousSubmodule_one_pow, Submodule.map_pow, homogeneousSubmodule_one_eq_span_X, Submodule.map_span,
    ← Set.range_comp]
  exact congrArg (fun η => Submodule.span ℂ (Set.range η) ^ k) (funext (aeval_X η))

theorem v526583 {B : Type} [CommRing B] [Algebra ℂ B] (η : σ → B) (s : B) {P : MvPolynomial σ ℂ} {k}
    (h : P.IsHomogeneous k) : aeval (fun i => η i * s) P = aeval η P * s ^ k := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun d hd => by
    simp only [h.degree_eq_sum_deg_support hd, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]

theorem v916255 {B : Type} [CommRing B] [Algebra ℂ B] {η : σ → B} {e : ℕ} (e0 : 0 < e) {P : MvPolynomial σ ℂ}
    (h : aeval (fun i => Polynomial.monomial e (η i)) P = 0) (k) : aeval η (homogeneousComponent k P) = 0 := by
  have t : ∀ j, aeval (fun i => Polynomial.monomial e (η i)) (homogeneousComponent j P) =
      Polynomial.monomial (e * j) (aeval η (homogeneousComponent j P)) := fun j => by
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, pow_mul]
    rw [v526583 _ _ (homogeneousComponent_isHomogeneous j P)]
    exact congrArg (· * _) (aeval_algebraMap_apply _ η _)
  obtain l | l := lt_or_ge P.totalDegree k
  · rw [homogeneousComponent_eq_zero _ _ l, map_zero]
  rw [← sum_homogeneousComponent P, map_sum] at h
  simpa [t, Polynomial.coeff_monomial, e0.ne', Nat.lt_succ_of_le l] using congrArg (Polynomial.coeff · (e * k)) h

theorem w385876 (η : σ → Y → ℂ) (P : MvPolynomial σ ℂ) (x) : aeval η P x = eval (fun i => η i x) P :=
  map_aeval η (Pi.evalRingHom _ x) P

theorem w123179 [Nonempty Y] (r : ℕ) (t : Fin r → Y → ℂ) : ∃ (m : ℕ) (η : Fin m → Y → ℂ) (C : ℝ), 0 ≤ C ∧
    (∀ i, η i ∈ Submodule.span ℂ (Set.range t)) ∧ (∀ x, ‖fun i => t i x‖ ≤ C * ‖fun i => η i x‖) ∧
      ∀ k (P : MvPolynomial (Fin m) ℂ), P.IsHomogeneous k → aeval η P = 0 → P = 0 := by
  induction r with
  | zero => exact ⟨0, t, 1, zero_le_one, (·.elim0), fun _ => (one_mul _).ge, fun k P _ h => MvPolynomial.funext fun w => by
      rw [Subsingleton.elim w fun i => t i (Classical.arbitrary Y), ← w385876, h, map_zero, Pi.zero_apply]⟩
  | succ r ih =>
    by_contra! n
    obtain ⟨k, P, p1, p2, w042049⟩ := n _ t 1 zero_le_one (fun i => Submodule.subset_span ⟨i, rfl⟩) fun _ => (one_mul _).ge
    obtain ⟨v, w573381⟩ := closure_nonempty_iff.1 ⟨0, w308310 (mul_ne_zero w042049 (X_ne_zero 0)) 0⟩
    rw [Set.mem_ofPred_eq, map_mul, eval_X, mul_ne_zero_iff] at w573381
    have s : ∀ (z : Fin (r + 1) → ℂ) (a : ℂ), eval (a • z) P = eval z P * a ^ k := fun z a =>
      (congrArg (eval · P) (funext fun i => mul_comm _ _)).trans (v526583 z a p1)
    obtain ⟨c, c0, hc⟩ := ((isCompact_sphere (0 : Fin (r + 1) → ℂ) 1).inter_right (isClosed_eq (continuous_eval P)
      continuous_zero)).exists_forall_le' (f := fun z => ‖fun i : Fin r => v 0 * z i.succ - v i.succ * z 0‖) (a := 0)
      (by fun_prop) fun z hz => norm_pos_iff.2 fun e => by
        have e : z = (z 0 / v 0) • v := funext (Fin.cases (div_mul_cancel₀ _ w573381.2).symm fun i => by
          rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff w573381.2]
          exact (mul_comm _ _).trans ((sub_eq_zero.1 (congrFun e i)).trans (mul_comm _ _)))
        rw [show z 0 / v 0 = 0 from by_contra fun n => mul_ne_zero w573381.1 (pow_ne_zero k n)
          ((s v _).symm.trans ((congrArg (eval · P) e.symm).trans hz.2)), zero_smul] at e
        simpa [e] using hz.1
    obtain ⟨m, η, C, C0, a, b, d⟩ := ih fun i => v 0 • t i.succ - v i.succ • t 0
    have u : ∀ i, t i ∈ Submodule.span ℂ (Set.range t) := fun i => Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨_, _, h1, h2, h3⟩ := n m η (c⁻¹ * C) (by positivity) (fun i => Submodule.span_le.2 (Set.range_subset_iff.2
      fun i => Submodule.sub_mem _ (Submodule.smul_mem _ _ (u _)) (Submodule.smul_mem _ _ (u _))) (a i)) fun x => by
      obtain z | z := (norm_nonneg fun i => t i x).eq_or_lt
      · rw [← z]; positivity
      have := hc (((‖fun i => t i x‖⁻¹ : ℝ) : ℂ) • fun i => t i x) ⟨by simp [norm_smul, z.ne'], by
        rw [Set.mem_ofPred_eq, s, ← w385876, p2, Pi.zero_apply, zero_mul, Pi.zero_apply]⟩
      rw [mul_assoc, le_inv_mul_iff₀ c0, ← le_mul_inv_iff₀ z]
      refine this.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (b x) (inv_pos.2 z).le))
      rw [mul_comm, ← norm_smul_of_nonneg (inv_pos.2 z).le]
      exact congrArg _ (funext fun i => by simp; ring)
    exact h3 (d _ _ h1 h2)

end w581521.w964983.v715206
