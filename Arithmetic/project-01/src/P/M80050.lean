import P.M23913
import P.M21518
import P.M26175
import P.M88787
import P.M40919
import P.M83603
import P.M13208
import P.M15890
import P.M35184
import P.M06556
import P.M42673
import P.M26732
import P.M19504

open w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace w357067.w664428

variable {K F M M' : w870640} {A : w589644 K} {B : w589644 F} {e : w340002 →+* ℂ} {ε : ℚ → w340002} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ w632472 A e}
  {j' : V (Fin g') →+ w632472 B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : w811617 (Fin g) →+ v790910.w207321 A} {π' : w811617 (Fin g') →+ v790910.w207321 B}

theorem w062698.w499379 (h : w062698 A Ω j) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) (x : Fin g → ℂ) :
    ∃ q : (Fin g → ℂ) → w529675 (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧ ∀ a a', w988684 j σ a a' →
      w443008 Ω a' = z → ∃ c : ℂ, (fun b => σ (v821038 4 Ω a b)) = c • q z := by
  classical
  have sg := h.sg
  obtain ⟨U, t, u, N, hu, w314287, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := sg.w867373
  obtain ⟨Λ, l1, w420966⟩ := w532184 sg
  obtain ⟨w456038, m, m0, w475049⟩ := h.ker
  have w373012 : ∀ x, N *ᵥ (N⁻¹ *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit w314287), one_mulVec]
  have w132158 : ∀ x, N⁻¹ *ᵥ (N *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit w314287), one_mulVec]
  have w484751 : Function.Surjective j := fun y => by
    obtain ⟨x, rfl⟩ := hu.surj y
    exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, w373012]⟩
  let S := v790910.w300491.map A (σ : ℂ →+* ℂ) (w509223 hσ)
  let S' := v790910.w300491.map A (σ.symm : ℂ →+* ℂ)
    (w509223 (σ := σ.symm) fun z hz => σ.symm_apply_eq.2 (hσ z hz).symm)
  have hS : ∀ y, (S y).v207258 = v790910.w756521 (σ : ℂ →+* ℂ) ≫ y.v207258 := fun _ => rfl
  have hS' : ∀ y, (S' y).v207258 = v790910.w756521 (σ.symm : ℂ →+* ℂ) ≫ y.v207258 := fun _ => rfl
  have w744042 : ∀ y, S (S' y) = y := fun y => v790910.w300491.ext (by
    rw [hS, hS', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    simp)
  have w341183 : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ v821038 4 Ω a = c • w619250 4 Ω (P a) := fun a =>
    ⟨_, w384488 _, hP ▸ sg.w176660 4 a⟩
  have w225860 : ∀ N : Matrix (Fin g) (Fin g) ℂ, Differentiable ℂ fun x : Fin g → ℂ => N *ᵥ x := fun N =>
    (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable
  let A : V (Fin g) ≃L[ℝ] (Fin g → ℂ) := P.trans (LinearEquiv.toContinuousLinearEquiv
    ((toLinearEquiv' (((m : ℝ) : ℂ) • N) (invertibleOfIsUnitDet _ (by
      rw [det_smul]
      exact (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast m0)) w314287).isUnit))).restrictScalars ℝ))
  have hA : ∀ a, A a = N *ᵥ w443008 Ω (m • a) := fun a => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, w371225, mulVec_smul, ← smul_mulVec, ← hP]
    rfl
  choose Q w828684 hQ using fun i k : w529675 (Fin g) 4 => w067181 hu (w655918 A)
    (by
      rintro _ ⟨l, hl, rfl⟩
      exact (congrArg u (hA l)).trans ((hj _).symm.trans (w475049 l hl)))
    (y := fun z => ![w619250 4 Ω (N⁻¹ *ᵥ z) i, w619250 4 Ω (N⁻¹ *ᵥ z) k])
    (differentiable_pi.2 fun r => by
      fin_cases r <;> exact (differentiable_pi.1 w420966.diff _).comp (w225860 _))
    (by
      rintro _ ⟨l, hl, rfl⟩
      obtain ⟨c, c1, c2⟩ := w193117 sg (nsmul_mem hl m)
      refine ⟨fun z => c (N⁻¹ *ᵥ z), c1.comp (w225860 _).continuous, fun z => ?_⟩
      rw [show N⁻¹ *ᵥ (z + _) = N⁻¹ *ᵥ z + w443008 Ω (m • l) from by
        rw [mulVec_add, ← w132158 (w443008 Ω _), ← hA]; rfl, c2]
      simp)
  let p := fun i k => MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.map (σ : ℂ →+* ℂ) (Q i k))
  have p0 : ∀ i k, p i k ≠ 0 := fun i k => by
    rw [map_ne_zero_iff _ (AlgEquiv.injective _),
      map_ne_zero_iff _ (MvPolynomial.map_injective _ σ.injective)]
    exact w828684 i k
  let τ : (Fin g → ℂ) → Fin g → ℂ := fun x i => v790910.ev (u x).v207258 U (t i)
  let C := ∏ i : _ × _, (p i.1 i.2).leadingCoeff
  have C0 : C ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.leadingCoeff_ne_zero.2 (p0 _ _)
  have w737203 := (hu.w499379 U 0).1
  have w698502 := w605986 w737203 (differentiableOn_pi.2 fun i => (hu.w499379 U (t i)).2)
  have w292593 : ∀ c : MvPolynomial (Fin g) ℂ, DifferentiableOn ℂ (fun x => MvPolynomial.eval (τ x) c)
      {x | ⊤ ≤ (u x).v207258 ⁻¹ᵁ U} := fun c x hx => (AnalyticAt.aeval_mvPolynomial
        (fun i => analyticAt_pi_iff.1 (w698502 x hx) i) c).differentiableAt.differentiableWithinAt
  let W₀ := {x | ⊤ ≤ (u x).v207258 ⁻¹ᵁ U} ∩ (fun x => MvPolynomial.eval (τ x) C) ⁻¹' {0}ᶜ
  have o₁ : IsOpen W₀ := (w292593 C).continuousOn.isOpen_inter_preimage w737203 isOpen_compl_singleton
  obtain ⟨x₀, hx₀⟩ : W₀.Nonempty := by
    have a1 := (w698502 0 hu.mem).hasStrictFDerivAt
    have a2 : HasStrictFDerivAt τ (ContinuousLinearEquiv.refl ℂ (Fin g → ℂ) :
        (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) 0 := by
      have : fderiv ℂ τ 0 = _ := hu.deriv.fderiv
      change HasStrictFDerivAt τ (fderiv ℂ τ 0) 0 at a1
      rwa [this] at a1
    obtain ⟨ε, e0, he⟩ := Metric.mem_nhds_iff.1
      (a2.map_nhds_eq_of_equiv ▸ image_mem_map (m := τ) (w737203.mem_nhds hu.mem))
    by_contra n
    refine C0 (MvPolynomial.funext_set (fun i => Metric.ball (τ 0 i) ε)
      (fun i => infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ e0)) fun y hy => ?_)
    obtain ⟨x, x1, rfl⟩ := he (show y ∈ _ by rwa [ball_pi _ e0])
    exact by_contra fun c => n ⟨x, x1, c⟩
  let G : AddSubgroup ((Fin g → ℂ) × V (Fin g)) :=
    { carrier := {r | S (j r.2) = j (P.symm r.1)}
      zero_mem' := by simp
      add_mem' := fun {a b} (a1 : _ = _) (w747348 : _ = _) => by simp [a1, w747348]
      neg_mem' := fun {a} (a1 : _ = _) => by simp [a1] }
  let ev : (Fin g → ℂ) → MvPolynomial (Fin g) ℂ →+* ℂ := fun z => MvPolynomial.eval (τ (N *ᵥ z))
  have e1 : ∀ z, (Pi.evalRingHom _ z).comp (Pi.ringHom ev) = ev z := fun _ => rfl
  obtain ⟨q, hq⟩ := w144958 (w697240 (w993465 sg) σ) G (w433119 g)
    (fun z => (w484751 (S' (j (P.symm z)))).imp fun a ha => (congrArg S ha).trans (w744042 _))
    (fun a b => by
      obtain ⟨c, c0, hc⟩ := w341183 a
      obtain ⟨c', w090228, hc'⟩ := w341183 b
      rw [← l1, ← hP, map_sub, ← w420966.inj]
      refine ⟨fun ⟨d, hd⟩ => ⟨c⁻¹ * (σ.symm d * c'), ?_⟩, fun ⟨d, hd⟩ =>
        ⟨σ (c * d * c'⁻¹), funext fun i => ?_⟩⟩
      · rw [mul_smul, mul_smul, ← hc', eq_inv_smul_iff₀ c0, ← hc]
        exact funext fun i => σ.injective (by simpa using congrFun hd i)
      · simp only [hc, hc', hd, Pi.smul_apply, smul_eq_mul, ← map_mul]
        congr 1
        field_simp)
    (fun a (ha : _ = _) => w456038 (v790910.w350878 _ _ _ (ha.trans (by simp))))
    (isClosed_of_closure_subset fun v w573381 => by
      by_cases v0 : v = 0
      · exact ⟨0, 0, by simp [v0]⟩
      obtain ⟨z, c, e⟩ := w420966.v417229 (y := fun i => σ.symm (v i))
        (fun e => v0 (funext fun i => by simpa using congrFun e i)) fun r d r1 r2 => by
          have k : ∀ y : _ → ℂ, MvPolynomial.eval (fun i => σ (y i)) (MvPolynomial.map σ r) =
              σ (MvPolynomial.eval y r) := fun y => (MvPolynomial.eval₂_eq_eval_map _ _ _).symm.trans
                (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) y r).symm
          have := closure_minimal (t := {y | MvPolynomial.eval y (MvPolynomial.map σ r) = 0}) (by
            rintro _ ⟨a, c, rfl⟩
            obtain ⟨c', -, hc⟩ := w341183 a
            refine (w421579.v565175 (r1.map _) _ _).trans (mul_eq_zero_of_right _ ((k _).trans ?_))
            rw [hc, w421579.v565175 r1, show MvPolynomial.eval _ r = 0 from r2 _, mul_zero, map_zero])
            (isClosed_eq (MvPolynomial.continuous_eval _) continuous_const) w573381
          refine σ.injective (((k _).symm.trans ?_).trans (map_zero σ).symm)
          simpa using this
      obtain ⟨a, rfl⟩ := P.surjective z
      obtain ⟨c', c0, hc⟩ := w341183 a
      refine ⟨a, σ (c * c'⁻¹), funext fun i => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, ← map_mul, hc, ← σ.symm_apply_eq, congrFun e i]
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp)
    (W := (fun x => N *ᵥ x) ⁻¹' W₀) (o₁.preimage (w225860 N).continuous)
    ⟨N⁻¹ *ᵥ x₀, Set.mem_preimage.2 ((w373012 x₀).symm ▸ hx₀)⟩
    (fun i k => (p i k).map (Pi.ringHom ev))
    (fun i k n => by
      rw [Polynomial.coeff_map]
      exact (w292593 _).comp (w225860 N).differentiableOn fun x hx => hx.1)
    (fun i k z hz c => hz.2 (by
      have := congrArg (Polynomial.coeff · (p i k).natDegree) c
      simp only [Polynomial.map_map, e1, Polynomial.coeff_map, Polynomial.coeff_zero] at this
      change ev z C = 0
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (i, k)) this))
    (fun i k z a hz (ha : _ = _) hi => by
      obtain ⟨c, c0, hc⟩ := w341183 a
      have m1 : (u (N *ᵥ z)).v207258 = v790910.w756521 (σ : ℂ →+* ℂ) ≫ (u (N *ᵥ w443008 Ω a)).v207258 := by
        rw [← hj, ← hS, ha, hj, ← hP, P.apply_symm_apply]
      obtain ⟨v1, v2⟩ := w413733.w201548 (σ : ℂ →+* ℂ) (u (N *ᵥ w443008 Ω a)).v207258 U (m1 ▸ hz.1)
      rw [hc, hP] at hi
      have b := congrArg σ (hQ i k _ v1 (by
        rw [w132158]; exact right_ne_zero_of_mul ((map_ne_zero σ).1 hi)))
      rw [Polynomial.eval₂_map, e1, Polynomial.eval₂_eq_eval_map,
        ← MvPolynomial.optionEquivLeft_elim_eval, ← MvPolynomial.eval₂_eq_eval_map]
      refine Eq.trans ?_ ((MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ _).symm.trans (b.trans (map_zero σ)))
      congr 1
      funext o
      cases o with
      | none => simp [hc, hP, w132158, mul_div_mul_left, c0]
      | some n => simp only [τ, m1, v2, Option.elim]; rfl) x
  refine ⟨q, hq.mono fun z hz => ⟨hz.1, fun a a' e1 e2 => hz.2 a ?_⟩⟩
  change _ = j (P.symm z)
  rw [← e2, ← hP, P.symm_apply_apply]
  exact v790910.w300491.ext e1

theorem w062698.v650697 (h : w062698 A Ω j) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) :
    J.w361910 Ω j σ (w391106 A hσ) := fun x => (h.w499379 hσ x).imp fun _ k => k.mono fun _ k =>
  ⟨k.1, fun a a' c => k.2 a a' ((w521204.w775124 hσ).2 c)⟩

theorem w062698.w069986 (h : w062698 A Ω j) : Function.Surjective j := fun y => by
  obtain ⟨U, t, u, N, hu, w314287, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.w867373
  obtain ⟨x, rfl⟩ := hu.surj y
  exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec,
    mul_nonsing_inv _ (Ne.isUnit w314287), one_mulVec]⟩

theorem w556319 (A : w589644 K) (e : w340002 →+* ℂ) (h : v790910.dim A = g) :
    ∃ (Ω : _) (j : V (Fin g) →+ w632472 A e), w062698 A Ω j := by
  subst h
  obtain ⟨c⟩ := w674088 K A
  obtain ⟨u, hu⟩ := c.exp (e.comp (algebraMap K w340002))
  have k := w413205 _ _ _ _ _ _ hu
  obtain ⟨H, h1, h2⟩ := w199792 hu k
  obtain ⟨Ω, N, m, -, s, n0, m0, w456038, w475049, -⟩ := J.w861435 k h1 h2
  obtain ⟨P, hP⟩ := s.w867373
  rw [← hP] at w456038 w475049
  exact ⟨Ω, (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom, rfl, s,
    ⟨w456038, m, m0, w475049⟩, _, c.t, u, N, hu, n0, fun a => by rw [← hP]; rfl⟩

end w357067.w664428

end
