import P.M67485
import P.M60240

section
open w403962.w393261 w403962.v310521 w403962.v227629 w403962.w730371 w403962.w732699
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace w403962.w864268.w552837

variable {K F M M' : w982096} {A : w667230 K} {B : w667230 F} {e : w456366 →+* ℂ} {ε : ℚ →
    w456366} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : w340506 (Fin g) →+ w967473 A e}
  {j' : w340506 (Fin g') →+ w967473 B e} {X : w366926 M e ε (Fin g)}
    {Y : w366926 M' e ε (Fin g')}
  {π : w882018 (Fin g) →+ w316265 A} {π' : w882018 (Fin g') →+ w316265 B}

theorem w567798.w432514 (h : w567798 A Ω j)
    {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) (x : Fin g → ℂ) :
    ∃ q : (Fin g → ℂ) → v892385 (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧ ∀ a a',
      w907663 j σ a a' →
      w635763 Ω a' = z → ∃ c : ℂ, (fun b => σ (w456002 4 Ω a b)) = c • q z := by
  classical
  have sg := h.sg
  obtain ⟨U, t, u, N, hu, w314287, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := sg.w643088
  obtain ⟨Λ, l1, w420966⟩ := w987837 sg
  obtain ⟨w456038, m, m0, w475049⟩ := h.ker
  have w373012 : ∀ x, N *ᵥ (N⁻¹ *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit w314287), one_mulVec]
  have w132158 : ∀ x, N⁻¹ *ᵥ (N *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit w314287), one_mulVec]
  have w484751 : Function.Surjective j := fun y => by
    obtain ⟨x, rfl⟩ := hu.surj y
    exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, w373012]⟩
  let S := w765524.w560990 A (σ : ℂ →+* ℂ) (w851199 hσ)
  let S' := w765524.w560990 A (σ.symm : ℂ →+* ℂ)
    (w851199 (σ := σ.symm) fun z hz => σ.symm_apply_eq.2 (hσ z hz).symm)
  have hS : ∀ y, (S y).v036027 = w894328 (σ : ℂ →+* ℂ) ≫ y.v036027 := fun _ => rfl
  have hS' : ∀ y, (S' y).v036027 = w894328 (σ.symm : ℂ →+* ℂ) ≫ y.v036027 :=
    fun _ => rfl
  have w744042 : ∀ y, S (S' y) = y := fun y => w765524.ext (by
    rw [hS, hS', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    simp)
  have w341183 : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ w456002 4 Ω a = c • w638621 4 Ω (P a) :=
    fun a =>
    ⟨_, w232323 _, hP ▸ sg.w332979 4 a⟩
  have w225860 : ∀ N : Matrix (Fin g) (Fin g) ℂ, Differentiable ℂ fun x : Fin g → ℂ => N *ᵥ x := fun N =>
    (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable
  let A : w340506 (Fin g) ≃L[ℝ] (Fin g → ℂ) := P.trans (LinearEquiv.toContinuousLinearEquiv
    ((toLinearEquiv' (((m : ℝ) : ℂ) • N) (invertibleOfIsUnitDet _ (by
      rw [det_smul]
      exact (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast m0)) w314287).isUnit))).restrictScalars ℝ))
  have hA : ∀ a, A a = N *ᵥ w635763 Ω (m • a) := fun a => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, w731808, mulVec_smul, ← smul_mulVec, ← hP]
    rfl
  choose Q w828684 hQ using fun i k : v892385 (Fin g) 4 =>
    w090805 hu (w371064 A)
    (by
      rintro _ ⟨l, hl, rfl⟩
      exact (congrArg u (hA l)).trans ((hj _).symm.trans (w475049 l hl)))
    (y := fun z => ![w638621 4 Ω (N⁻¹ *ᵥ z) i,
      w638621 4 Ω (N⁻¹ *ᵥ z) k])
    (differentiable_pi.2 fun r => by
      fin_cases r <;> exact (differentiable_pi.1 w420966.diff _).comp (w225860 _))
    (by
      rintro _ ⟨l, hl, rfl⟩
      obtain ⟨c, c1, c2⟩ := w416025 sg (nsmul_mem hl m)
      refine ⟨fun z => c (N⁻¹ *ᵥ z), c1.comp (w225860 _).continuous, fun z => ?_⟩
      rw [show N⁻¹ *ᵥ (z + _) = N⁻¹ *ᵥ z + w635763 Ω (m • l) from by
        rw [mulVec_add, ← w132158 (w635763 Ω _), ← hA]; rfl, c2]
      simp)
  let p := fun i k => MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.map (σ : ℂ →+* ℂ) (Q i k))
  have p0 : ∀ i k, p i k ≠ 0 := fun i k => by
    rw [map_ne_zero_iff _ (AlgEquiv.injective _),
      map_ne_zero_iff _ (MvPolynomial.map_injective _ σ.injective)]
    exact w828684 i k
  let τ : (Fin g → ℂ) → Fin g → ℂ := fun x i => w331436 (u x).v036027 U (t i)
  let C := ∏ i : _ × _, (p i.1 i.2).leadingCoeff
  have C0 : C ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.leadingCoeff_ne_zero.2 (p0 _ _)
  have w737203 := (hu.w499379 U 0).1
  have w698502 := w261537 w737203 (differentiableOn_pi.2 fun i =>
    (hu.w499379 U (t i)).2)
  have w292593 : ∀ c : MvPolynomial (Fin g) ℂ, DifferentiableOn ℂ (fun x => MvPolynomial.eval (τ x) c)
      {x | ⊤ ≤ (u x).v036027 ⁻¹ᵁ U} := fun c x hx => (AnalyticAt.aeval_mvPolynomial
        (fun i => analyticAt_pi_iff.1 (w698502 x hx) i) c).differentiableAt.differentiableWithinAt
  let W₀ := {x | ⊤ ≤ (u x).v036027 ⁻¹ᵁ U} ∩ (fun x => MvPolynomial.eval (τ x) C) ⁻¹' {0}ᶜ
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
  let G : AddSubgroup ((Fin g → ℂ) × w340506 (Fin g)) :=
    { carrier := {r | S (j r.2) = j (P.symm r.1)}
      zero_mem' := by simp
      add_mem' := fun {a b} (a1 : _ = _) (w747348 : _ = _) => by simp [a1, w747348]
      neg_mem' := fun {a} (a1 : _ = _) => by simp [a1] }
  let ev : (Fin g → ℂ) → MvPolynomial (Fin g) ℂ →+* ℂ := fun z => MvPolynomial.eval (τ (N *ᵥ z))
  have e1 : ∀ z, (Pi.evalRingHom _ z).comp (RingHom.pi ev) = ev z := fun _ => rfl
  obtain ⟨q, hq⟩ :=
    w375661 (w615034
    (w153325 sg) σ) G (w872015 g)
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
    (fun a (ha : _ = _) => w456038 (w973172 _ _ _ (ha.trans (by simp))))
    (isClosed_of_closure_subset fun v w573381 => by
      by_cases v0 : v = 0
      · exact ⟨0, 0, by simp [v0]⟩
      obtain ⟨z, c, e⟩ := w420966.w341534 (y := fun i => σ.symm (v i))
        (fun e => v0 (funext fun i => by simpa using congrFun e i)) fun r d r1 r2 => by
          have k : ∀ y : _ → ℂ, MvPolynomial.eval (fun i => σ (y i)) (MvPolynomial.map σ r) =
              σ (MvPolynomial.eval y r) :=
                fun y => (MvPolynomial.eval₂_eq_eval_map _ _ _).symm.trans
                (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) y r).symm
          have := closure_minimal (t := {y | MvPolynomial.eval y (MvPolynomial.map σ r) = 0}) (by
            rintro _ ⟨a, c, rfl⟩
            obtain ⟨c', -, hc⟩ := w341183 a
            refine (w032387 (r1.map _) _ _).trans (mul_eq_zero_of_right _
              ((k _).trans ?_))
            rw [hc, w032387 r1, show MvPolynomial.eval _ r = 0 from r2 _,
              mul_zero, map_zero])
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
    (fun i k => (p i k).map (RingHom.pi ev))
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
      have m1 : (u (N *ᵥ z)).v036027 = w894328 (σ : ℂ →+* ℂ) ≫
        (u (N *ᵥ w635763 Ω a)).v036027 := by
        rw [← hj, ← hS, ha, hj, ← hP, P.apply_symm_apply]
      obtain ⟨v1, v2⟩ :=
        w281457 (σ : ℂ →+* ℂ) (u (N *ᵥ w635763 Ω a)).v036027 U (m1 ▸ hz.1)
      rw [hc, hP] at hi
      have b := congrArg σ (hQ i k _ v1 (by
        rw [w132158]; exact right_ne_zero_of_mul ((map_ne_zero σ).1 hi)))
      rw [Polynomial.eval₂_map, e1, Polynomial.eval₂_eq_eval_map,
        ← MvPolynomial.optionEquivLeft_elim_eval, ← MvPolynomial.eval₂_eq_eval_map]
      refine Eq.trans ?_ ((MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ _).symm.trans
        (b.trans (map_zero σ)))
      congr 1
      funext o
      cases o with
      | none => simp [hc, hP, w132158, mul_div_mul_left, c0]
      | some n => simp only [τ, m1, v2, Option.elim]; rfl) x
  refine ⟨q, hq.mono fun z hz => ⟨hz.1, fun a a' e1 e2 => hz.2 a ?_⟩⟩
  change _ = j (P.symm z)
  rw [← e2, ← hP, P.symm_apply_apply]
  exact w765524.ext e1

theorem w567798.w000105 (h : w567798 A Ω j) {σ : RingAut ℂ}
    (hσ : ∀ z ∈ K, σ (e z) = e z) :
    v935882.w087443 Ω j σ (w615280 A hσ) :=
      fun x => (h.w432514 hσ x).imp fun _ k => k.mono fun _ k =>
  ⟨k.1, fun a a' c => k.2 a a' ((w883507 hσ).2 c)⟩

theorem w567798.surjective (h : w567798 A Ω j) : Function.Surjective j :=
    fun y => by
  obtain ⟨U, t, u, N, hu, w314287, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.w643088
  obtain ⟨x, rfl⟩ := hu.surj y
  exact ⟨P.symm (N⁻¹ *ᵥ x), by rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec,
    mul_nonsing_inv _ (Ne.isUnit w314287), one_mulVec]⟩

theorem w527136 (A : w667230 K) (e : w456366 →+* ℂ)
    (h : w997497 A = g) :
    ∃ (Ω : _) (j : w340506 (Fin g) →+ w967473 A e), w567798 A Ω j := by
  subst h
  obtain ⟨c⟩ := w594897 K A
  obtain ⟨u, hu⟩ := c.exp (e.comp (algebraMap K w456366))
  have k := w971646 _ _ _ _ _ _ hu
  obtain ⟨H, h1, h2⟩ := w433976 hu k
  obtain ⟨Ω, N, m, -, s, n0, m0, w456038, w475049, -⟩ := v935882.w948959 k h1 h2
  obtain ⟨P, hP⟩ := s.w643088
  rw [← hP] at w456038 w475049
  exact ⟨Ω, (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom, rfl, s,
    ⟨w456038, m, m0, w475049⟩, _, c.t, u, N, hu, n0, fun a => by rw [← hP]; rfl⟩

end w403962.w864268.w552837

end

end

section
open w403962.w393261 w403962.v227629 w403962.w730781 w403962.w732699
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace w403962.w864268.w552837

variable {K F M M' : w982096} {A : w667230 K} {B : w667230 F} {e : w456366 →+* ℂ} {ε : ℚ →
    w456366} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : w340506 (Fin g) →+ w967473 A e}
  {j' : w340506 (Fin g') →+ w967473 B e} {X : w366926 M e ε (Fin g)}
    {Y : w366926 M' e ε (Fin g')}
  {π : w882018 (Fin g) →+ w316265 A} {π' : w882018 (Fin g') →+ w316265 B}

private theorem w083099 {σ : RingAut ℂ} (k : ∀ z,
    σ (e z) = e z) {Q : w967473 A e} (h : IsOfFinAddOrder Q) :
    w615280 A (fun z _ => k z) Q = Q := by
  obtain ⟨m, m₀, q⟩ := h.exists_nsmul_eq_zero
  obtain ⟨P, rfl⟩ :=
    w653375
    (w358375 w600479) rfl m₀.ne' q
  exact w432014 (RingHom.ext k) _ _ rfl P

theorem w567798.v686503 (h : w567798 A Ω j) {a} {n : ℕ} (n0 : n ≠ 0)
    (k : n • a ∈ w872015 g) : IsOfFinAddOrder (j a) := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m * n, by positivity, by
    rw [← map_nsmul, mul_smul, hm _ k]⟩

theorem w567798.w053124 (h : w567798 A Ω j) {c : ℂ}
    {θ : w882018 (Fin g) → w456366} (m : w246677 e Ω c ε θ) {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) {a a'} (p : w615280 A (fun z _ => k z) (j a) = j a') :
    v106995.w340282 (σ ∘ w638621 4 Ω (w635763 Ω a))
      (w638621 4 Ω (w635763 Ω a')) := by
  have s := h.sg
  obtain ⟨Λ, -, w420966⟩ := w987837 s
  obtain ⟨P, hP⟩ := s.w643088
  obtain ⟨q, hq⟩ := h.w000105 (fun z _ => k z) (P a')
  have n0 : ∀ b, (fun i => σ (w456002 4 Ω b i)) ≠ 0 :=
    (w615034 (w153325 s) σ).ne
  have key : ∀ i l, q (P a') i * w638621 4 Ω (P a') l = q
    (P a') l * w638621 4 Ω (P a') i := fun i l => by
    have c1 := fun i l => ((continuousAt_pi.1 hq.self_of_nhds.1.continuousAt i).mul
      (continuousAt_pi.1 (w420966.diff (P a')).continuousAt l)).comp P.continuous.continuousAt
    refine tendsto_nhds_unique_of_frequently_eq (c1 i l) (c1 l i)
      (((mem_closure_iff_frequently.1 (w573691 a')).and_eventually
        (P.continuous.continuousAt.eventually hq)).mono fun b ⟨r, _, w⟩ => ?_)
    obtain ⟨b, rfl⟩ := w877994 r
    obtain ⟨n, n1, w570428⟩ := w123647 b
    obtain ⟨d, hd⟩ :=
      w _ _ (w083099 k (h.v686503 n1
      (w273587.2 w570428))) (by rw [hP])
    have d0 : d ≠ 0 := fun z => n0 _ (by rw [hd, z, zero_smul])
    have v : ∀ i, w456002 4 Ω (w940000 b) i = c * e (w880829 4 ε θ b i) :=
      fun i => by
      rw [← w382175, w880829, w880829, map_mul, m.ex, m.w456816,
        mul_left_comm]
    have v' := s.w332979 4 (w940000 b)
    generalize hx : w244397 _ = x at v'
    have e1 := fun i => congrFun hd i
    have e2 := fun i => congrFun v' i
    simp only [v, map_mul, k, Pi.smul_apply, smul_eq_mul, ← hP] at e1 e2
    refine mul_left_cancel₀ (mul_ne_zero d0 (hx ▸ w232323 _ : x ≠ 0)) ?_
    simp only [Function.comp, Pi.mul_apply]
    rw [mul_mul_mul_comm, mul_mul_mul_comm d x, ← e1, ← e1, ← e2, ← e2]
    ring
  obtain ⟨d, hd⟩ := hq.self_of_nhds.2 a a' p (by rw [hP])
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (w420966.ne (P a'))
  replace hl : w638621 4 Ω (P a') l ≠ 0 := hl
  have v' := s.w332979 4 a
  generalize hx : w244397 _ = x at v'
  have x0 : σ x ≠ 0 := (map_ne_zero σ).2 (hx ▸ w232323 _)
  have E : σ ∘ w638621 4 Ω (w635763 Ω a) =
      (d * q (P a') l / (σ x * w638621 4 Ω (P a') l)) • w638621 4 Ω
        (w635763 Ω a') := funext fun i => by
    have := congrFun hd i
    simp only [v', Pi.smul_apply, smul_eq_mul, map_mul, Function.comp, ← hP] at this ⊢
    field_simp
    linear_combination w638621 4 Ω (P a') l * this + d * key i l
  exact ⟨_, fun z => w420966.ne (w635763 Ω a) (funext fun i => by simpa [z] using congrFun E i), E⟩

theorem w567798.w362885 (h : w567798 A Ω j)
    (h' : w567798 B Ω' j') {c : ℂ} {θ : w882018 (Fin g') →
    w456366} (m : w246677 e Ω' c ε θ)
    {f : w967473 A e →+ w967473 B e} {N : Matrix (Fin g') (Fin g) ℂ}
    (l : ∀ a a', w635763 Ω' a' = N *ᵥ w635763 Ω a → f (j a) = j' a') {σ : RingAut ℂ}
    (k : ∀ z, σ (e z) = e z) (Q) :
      f (w615280 A (fun z _ => k z) Q) = w615280 B (fun z _ => k z) (f Q) := by
  obtain rfl := h.dim
  obtain ⟨U, t, u, L, hu, w763331, hj⟩ := h.exp
  obtain ⟨P, hP⟩ := h.sg.w643088
  obtain ⟨P', hP'⟩ := h'.sg.w643088
  obtain ⟨Λ, l1, w420966⟩ := w987837 h'.sg
  let p := QuotientAddGroup.mk' Λ
  have em : v106995.w095989 p (w638621 4 Ω') :=
    ⟨QuotientAddGroup.mk'_surjective Λ, w420966.diff, w420966.ne,
    fun z w => (Iff.trans ⟨fun ⟨c, _, e⟩ => ⟨c, e⟩, fun ⟨c, e⟩ =>
      ⟨c, w520923 w420966 e, e⟩⟩
      (w420966.inj z w)).trans QuotientAddGroup.eq_iff_sub_mem.symm, w420966.w729444,
    w420966.w115587.imp fun C a => ⟨a.1, fun z => (a.2 z).imp fun w b =>
      ⟨b.1, QuotientAddGroup.eq_iff_sub_mem.2 b.2⟩⟩⟩
  have w044465 : ∀ a, p (P' a) = 0 ↔ a ∈ w872015 g' := fun a =>
    (QuotientAddGroup.eq_zero_iff _).trans (hP' ▸ l1 a)
  obtain ⟨κ, hκ⟩ : ∃ κ : w967473 B e →+ _, ∀ a, κ (j' a) = p (P' a) :=
    ⟨_, j'.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv h'.surjective)
      ⟨p.comp P'.toLinearEquiv.toAddMonoidHom, fun a ha => (w044465 a).2 (h'.ker.1 ha)⟩⟩
  obtain ⟨n, n0, hn⟩ := h'.ker.2
  have w776711 : ∀ R, κ R = 0 → n • R = 0 := fun R z => by
    obtain ⟨a, rfl⟩ := h'.surjective R
    rw [← map_nsmul, hn a ((w044465 a).1 ((hκ a).symm.trans z))]
  have w244205 : Function.Surjective κ := fun y => by
    obtain ⟨z, rfl⟩ := em.w069986 y
    exact ⟨j' (P'.symm z), by rw [hκ, P'.apply_symm_apply]⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : _ →+ _, ∀ R, μ (κ R) = κ (w615280 B (fun z _ => k z) R) :=
    ⟨_, κ.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv w244205)
      ⟨κ.comp (w615280 B fun z _ => k z), fun R z =>
        (congrArg κ (w083099 k
        (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n0.bot_lt, w776711 R z⟩))).trans z⟩⟩
  have sp := (w971646 _ _ _ _ _ _ hu).2
  have kf : ∀ x, κ.comp f (u x) = p ((N * L⁻¹) *ᵥ x) := fun x => by
    have := l (P.symm (L⁻¹ *ᵥ x)) (P'.symm ((N * L⁻¹) *ᵥ x)) (by
      rw [← hP, ← hP', P.apply_symm_apply, P'.apply_symm_apply, mulVec_mulVec])
    rw [hj, ← hP, P.apply_symm_apply, mulVec_mulVec, mul_nonsing_inv _ w763331.isUnit,
      one_mulVec] at this
    rw [AddMonoidHom.comp_apply, this, hκ, P'.apply_symm_apply]
  obtain ⟨N', hN⟩ :=
    w544990 hu sp em em kf (w851199 fun z _ =>
    k z) (m := μ) fun z z' w => by
    obtain ⟨a, rfl⟩ := P'.surjective z
    obtain ⟨a', q⟩ := h'.surjective (w615280 B (fun z _ => k z) (j' a))
    rw [← hκ, hμ, ← q, hκ] at w
    obtain ⟨x, x0, e1⟩ := h'.w053124 m k q.symm
    obtain ⟨y, w253539, e2⟩ := (em.inj _ _).2 w
    rw [← hP'] at e1
    exact ⟨x * y, mul_ne_zero x0 w253539, by rw [e1, e2, smul_smul]⟩
  have z := w716161 sp em.w351826 (L := N'.mulVecLin -
    (N * L⁻¹).mulVecLin) fun x w => by
    rw [LinearMap.sub_apply, map_sub, mulVecLin_apply, mulVecLin_apply,
      ← hN _ x (w083099 k w),
      ← kf, AddMonoidHom.comp_apply, hμ, w083099 k (f.isOfFinAddOrder w),
        sub_self]
  obtain ⟨a, rfl⟩ := h.surjective Q
  obtain ⟨x, hx⟩ := hu.surj (w615280 A (fun z _ => k z) (j ((n : ℝ)⁻¹ • a)))
  have := hN _ x hx.symm
  rw [show N' *ᵥ x = (N * L⁻¹) *ᵥ x from sub_eq_zero.1 (LinearMap.congr_fun z x), ← kf, hx,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hμ, ← sub_eq_zero, ← map_sub] at this
  have := w776711 _ this
  simp only [smul_sub, ← map_nsmul, v935882.w968668 n0] at this
  exact (sub_eq_zero.1 this).symm

end w403962.w864268.w552837

end

end
