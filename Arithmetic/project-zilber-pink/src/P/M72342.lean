import P.M57200
import P.M69060
import P.M76796
import P.M28067
set_option autoImplicit false
noncomputable section
namespace w581521.v783488
open Matrix Complex Filter Topology Metric w810138.w468798 w228282.w468798
open w810138 (w478944 w890648)
open w228282.w468798.P (w899913 w042638 w055843)

theorem w846424 (w711191 : w971535) (w958031 : w006284) (f1 : w459039) (f2 : w367924) (w207706 : w931733) : w809032 := by
  intro G m _ U P f w512847 j
  rcases U.Ω.eq_empty_or_nonempty with h0 | h0
  · exact ⟨1, one_ne_zero, by simp [h0]⟩
  obtain ⟨s, s1, s2⟩ := (w711191 _ m (MvPolynomial.zeroLocus ℂ P) id).1 (w512847.2 ▸ h0.image _)
  let i : Fin s.card → m := fun a => (s.equivFin.symm a).1
  have t1 : w804539 (MvPolynomial.zeroLocus ℂ P) fun z => z ∘ i := w899913 s1 s.equivFin.symm
  have t2 : ∀ j, w073487 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j := fun j =>
    w042638 (s2 j) s.equivFin.symm
  choose R w669257 hR using t2
  obtain ⟨Q, hQ⟩ := w958031 _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [w669257 j, j.elim])
  have w087246 : ∀ z ∈ MvPolynomial.zeroLocus ℂ P, ∀ j, w634623 (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j =>
    let ⟨_, _, k⟩ := hQ (.inl j)
    w055843 k (hR j z hz)
  obtain ⟨w579066, σ, w747348, w583709⟩ := w207706 G m _ U Q _ i (by
    simp only [MvPolynomial.zeroLocus, Set.setOf_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_eq (MvPolynomial.continuous_eval p) continuous_const) w512847.2.subset w087246 fun w hw => by
    obtain ⟨z, w617143, w020316⟩ := f1 m _ _ i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩
      t1 w087246 w hw
    exact ⟨z, MvPolynomial.zeroLocus_anti_mono (MvPolynomial.le_vanishingIdeal_zeroLocus P) w617143, w020316⟩
  have le : s.card ≤ Fintype.card (w612121 G) := by
    have d1 : HasFDerivAt (Prod.fst ∘ σ) (fderiv ℂ (Prod.fst ∘ σ) w579066) w579066 :=
      (analyticAt_fst.comp w747348).differentiableAt.hasFDerivAt
    have d2 := (AnalyticAt.pi fun a => analyticAt_pi_iff.1 (U.w464246 _ w583709.self_of_nhds.1.2.1) (i a)
      ).differentiableAt.hasFDerivAt
    have d3 := (HasFDerivAt.comp (g := fun y a => U.x y (i a)) (f := Prod.fst ∘ σ) w579066 d2 d1).unique
      ((hasFDerivAt_id w579066).congr_of_eventuallyEq (w583709.mono fun w hw => hw.2.2))
    have w674330 : Function.Injective (fderiv ℂ (Prod.fst ∘ σ) w579066) := fun a b k => by
      have e1 := congrArg (fun L => L a) d3
      have e2 := congrArg (fun L => L b) d3
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1 e2
      rw [← e1, ← e2]
      exact congrArg _ k
    simpa using LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℂ (Prod.fst ∘ σ) w579066).toLinearMap) w674330
  obtain ⟨k⟩ : Nonempty (Fin (s.card + 1) ↪ Option (w612121 G)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_option]; omega)
  obtain ⟨T, w744651, hT⟩ := (f2 m _ P i w512847.1 t1 fun j => ⟨R j, w669257 j, hR j⟩).2
    fun a => MvPolynomial.X ((k a).elim j f)
  refine ⟨MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.rename k T), fun e => w744651
    (MvPolynomial.rename_injective _ k.injective (((map_eq_zero_iff _ (AlgEquiv.injective _)).1 e).trans
      (map_zero _).symm)), fun v w573381 => ?_⟩
  have w617143 := (MvPolynomial.mem_zeroLocus_iff.1 (w512847.2.superset ⟨v, w573381, rfl⟩)) _ hT
  rw [w634623, ← MvPolynomial.optionEquivLeft_elim_eval, MvPolynomial.eval_rename, ← w617143,
    MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
  congr 2
  funext a
  rcases h : k a with _ | p <;> simp [h]

variable {D : w063846} {c : w122178 D} {M : ℕ}
theorem w887782 {f f' : w295602 D.n ℝ → ℂ} (h : f ∈ D.w414667) (e : ∀ y ∈ D.X, f' y = f y) : f' ∈ D.w414667 :=
  ⟨h.1.imp fun _ x => ⟨x.1, fun y hy => (e y hy).trans (x.2 y hy)⟩, h.2.imp fun _ x => x.imp fun _ z y hy => e y hy ▸ z y hy⟩
theorem w371974.v749107 {a ρ w418446 w193074} (h : w371974 c M a ρ w418446 w193074) (γ : D.w499190 M) {v} (w573381 : v ∈ c.Ω) : c.pt (a γ v) = v089970 γ.1 (c.pt v) := by
  rw [(h.1 γ v).1, (c.bij.2 _ (w851393.w893910 (w851393.w206181 γ.2) (c.bij.1 v w573381).1)).2.1]
theorem w122178.co (c : w122178 D) {v} (w573381 : v ∈ c.Ω) : D.co D.y₀ (c.pt v) = c.B *ᵥ v := by
  rw [← (c.bij.2 _ (c.bij.1 v w573381).1).2.2, (c.bij.1 v w573381).2]
theorem w530141 {A κ : Type} [TopologicalSpace A] [T2Space A] [Fintype κ] {K : Set A} (hK : IsCompact K) {f : A → κ → ℂ}
    (hf : ContinuousOn f K) (𝒰 : Finset κ) (C : ℝ) : IsCompact {p ∈ K | ∀ k ∈ 𝒰, ‖f p‖ ≤ C * ‖f p k‖} :=
  hK.of_isClosed_subset (hf.preimage_isClosed_of_isClosed (t := {x : κ → ℂ | ∀ k ∈ 𝒰, ‖x‖ ≤ C * ‖x k‖}) hK.isClosed (by
    simp only [Set.setOf_forall]
    exact isClosed_biInter fun k _ => isClosed_le (by fun_prop) (by fun_prop))) fun _ h => h.1
theorem w189964 {κ : Type} [Fintype κ] {x : κ → ℂ} {C : ℝ} {k : κ} (h : ‖x‖ ≤ C * ‖x k‖) (n : x ≠ 0) : x k ≠ 0 := fun e =>
  n (norm_le_zero_iff.1 (by rwa [e, norm_zero, mul_zero] at h))
theorem w042032 {κ : Type} [Fintype κ] {x y : κ → ℂ} (p : w478944 x y) {C : ℝ} {k : κ} : ‖y‖ ≤ C * ‖y k‖ ↔ ‖x‖ ≤ C * ‖x k‖ := by
  obtain ⟨s, hs, rfl⟩ := p
  rw [norm_smul, Pi.smul_apply, norm_smul, mul_left_comm, mul_le_mul_iff_right₀ (norm_pos_iff.2 hs)]
theorem w897563 (c : w122178 D) (hM : 0 < M) {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯} {T 𝒰 : Finset κ} (hT : T ∈ 𝒯)
    (s : T ⊆ 𝒰) (C : ℝ) {a : D.w498032} {Θ} (e : a.Ext M θ 𝒯 Θ) (n : ∀ p ∈ closedBall 0 1 ×ˢ (D.co D.y₀ '' a.K), Θ p ≠ 0) :
    ∃ R : ℝ, ∀ y ∈ a.set, (∀ k ∈ 𝒰, ‖θ y‖ ≤ C * ‖θ y k‖) → ‖y‖ ≤ R := by
  obtain ⟨e1, e2, η, w512593, w694113⟩ := e
  obtain ⟨B, hB⟩ := a.w236842
  obtain ⟨b, hb⟩ := (w530141 ((isCompact_closedBall _ _).prod (a.w115587.1.image_of_continuousOn
    ((((continuous_const.matrix_mulVec continuous_id).comp_continuousOn c.w464246.2).congr
      fun y hy => (c.bij.2 y hy).2.2.symm).mono a.w115587.2))) e1.continuousOn 𝒰 C).exists_bound_of_continuousOn
    (f := fun p j => (p.1 j)⁻¹) (continuousOn_pi.2 fun j => ContinuousOn.inv₀ (by fun_prop) fun p hp z =>
      Finset.prod_ne_zero_iff.2 (fun k hk => w189964 (hp.2 k (s hk)) (n p hp.1)) (e2 p hp.1 T hT ⟨j, z⟩))
  refine ⟨B + ∑ j, M * b / 2 * ‖fun i => (a.N j i : ℝ)‖, fun y ⟨t, t0, x, hx, tr⟩ h => ?_⟩
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have w770535 : ∀ j, ‖w810138.ex (I * t j / (2 * M))‖ = Real.exp (-(Real.pi * (t j / M))) := fun j => by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    rw [← Complex.norm_exp_ofReal, w810138.ex]
    congr 2
    push_cast
    field_simp
    simp
  have p := (w694113 x hx).self_of_nhdsWithin (a.w115587.2 hx) _ y (fun j => by simpa using (neg_neg_of_pos w512593).trans_le (t0 j)) tr
  have k := hb _ ⟨⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (w770535 j).trans_le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg Real.pi_pos.le (div_nonneg (t0 j) M0.le))))), x, hx, rfl⟩,
    fun k hk => (w042032 p).1 (h k hk)⟩
  refine (norm_le_add_norm_add y _).trans (add_le_add (hB t t0 x hx y tr) (norm_sum_le_of_le _ fun j _ => ?_))
  have w456038 := (norm_le_pi_norm _ j).trans k
  rw [norm_inv, w770535, ← Real.exp_neg, neg_neg] at w456038
  have w475049 := Real.add_one_le_exp (Real.pi * (t j / M))
  have w303567 := le_mul_of_one_le_left (div_nonneg (t0 j) M0.le) (one_le_two.trans Real.two_le_pi)
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (t0 j) zero_le_two)]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ((div_le_iff₀' M0).1 (by linarith)) zero_le_two) (norm_nonneg _)

theorem w667821 {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯} (hB : D.Base M θ 𝒯)
    (hA : ∀ k, AnalyticOnNhd ℂ (fun v => θ (c.pt v) k) c.Ω) {c₀ : κ} {v} (w573381 : v ∈ c.Ω) (h0 : θ (c.pt v) c₀ ≠ 0) :
    ∃ f : Fin c.N → κ, Function.Injective (fderiv ℂ (fun y p => w810138.F.v343061 θ c₀ (c.pt y) (f p)) v) := by
  classical
  obtain ⟨w825371, -, -, inj, -⟩ := c.op
  have hR : ∀ k, DifferentiableAt ℂ (fun y => w810138.F.v343061 θ c₀ (c.pt y) k) v := fun k =>
    ((hA k v w573381).div (hA c₀ v w573381) h0).differentiableAt
  obtain ⟨f, hf⟩ := w872726
    (fun k => (fderiv ℂ (fun y => w810138.F.v343061 θ c₀ (c.pt y) k) v : (Fin c.N → ℂ) →ₗ[ℂ] ℂ)) fun z hz => by
      obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 ((show ContinuousAt (fun t : ℂ => v + t • z) 0 by
        fun_prop).eventually (w825371.mem_nhds (by simpa using w573381)))
      have m : ∀ t ∈ ball (0 : ℂ) 1, v + t • (ε : ℂ) • z ∈ c.Ω := fun t ht => by
        rw [smul_smul]
        refine hε _ (mem_ball_zero_iff.2 ?_)
        rw [norm_mul, Complex.norm_of_nonneg ε0.le]
        exact mul_lt_of_lt_one_left ε0 (mem_ball_zero_iff.1 ht)
      replace hz : ∀ k, fderiv ℂ (fun y => w810138.F.v343061 θ c₀ (c.pt y) k) v ((ε : ℂ) • z) = 0 := fun k => by
        rw [map_smul]; exact smul_eq_zero_of_right _ (hz k)
      refine (smul_eq_zero.1 (?_ : (ε : ℂ) • z = 0)).resolve_left (ofReal_ne_zero.2 ε0.ne')
      generalize (ε : ℂ) • z = w at m hz
      by_contra w579066
      have d : ∀ s, HasDerivAt (fun t : ℂ => v + t • w) w s := fun s => by
        simpa using ((hasDerivAt_id s).smul_const w).const_add v
      have w187344 : ∀ i s, HasDerivAt (fun t : ℂ => (c.B *ᵥ (v + t • w)) i) ((c.B *ᵥ w) i) s := fun i s => by
        simpa [mulVec_add, mulVec_smul] using ((hasDerivAt_id s).mul_const ((c.B *ᵥ w) i)).const_add ((c.B *ᵥ v) i)
      refine w579066 (inj (funext fun i => ((w187344 i 0).congr_of_eventuallyEq (mem_of_superset (ball_mem_nhds 0 one_pos)
        fun t ht => congrFun (c.co (m t ht)) i)).deriv.symm.trans ((hB.w729444 (fun t => c.pt (v + t • w)) ⟨fun i t ht =>
          (w187344 i t).differentiableAt.differentiableWithinAt.congr (fun s hs => congrFun (c.co (m s hs)) i)
            (congrFun (c.co (m t ht)) i), fun t ht => (c.bij.1 _ (m t ht)).1, 1 / 2, by norm_num, fun e => w579066 ?_⟩
          (fderiv ℂ (fun y => θ (c.pt y) c₀) v w / θ (c.pt v) c₀) (fun k => ?_) i).trans (by simp))))
      · have := congrArg c.cd e
        rw [(c.bij.1 _ (m _ (by norm_num))).2, (c.bij.1 _ (m _ (by norm_num))).2] at this
        simpa using this
      · have h3 : (fun y => θ (c.pt y) k) =ᶠ[𝓝 v] (fun y => w810138.F.v343061 θ c₀ (c.pt y) k) * fun y => θ (c.pt y) c₀ :=
          ((hA c₀ v w573381).continuousAt.eventually_ne h0).mono fun y hy => (div_mul_cancel₀ _ hy).symm
        refine ((hA k v w573381).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (d 0) (by simp)).deriv.trans ?_
        rw [h3.fderiv_eq, fderiv_mul (hR k) (hA c₀ v w573381).differentiableAt]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hz, zero_smul, add_zero]
        unfold w810138.F.v343061
        ring
  refine ⟨f, ?_⟩
  rw [fderiv_pi fun p => hR (f p)]
  exact (injective_iff_map_eq_zero _).2 fun z hz => hf z fun p => congrFun hz p

theorem v463399 (hc : Lie.w725101) : w676741 := by
  intro w666817 w182488 w457948 D c M a ρ w418446 w193074 h₁ h₂ w583643 κ _ θ 𝒯 hM hB T hT 𝒰 w605006 c₀ hc₀
  classical
  obtain ⟨-, -, -, -, w499379⟩ := w457948 D c
  obtain ⟨w825371, w144612, -⟩ := c.op
  have hA : ∀ k, AnalyticOnNhd ℂ (fun v => θ (c.pt v) k) c.Ω := fun k => (w499379 _).1 (hB.w499379 k).1
  have w667821 := fun v => w667821 (v := v) (c₀ := c₀) hB hA
  have hπ : AnalyticOnNhd ℂ (fun v => ∏ k ∈ 𝒰, θ (c.pt v) k) c.Ω := fun v w573381 =>
    Finset.analyticAt_fun_prod _ fun k _ => hA k v w573381
  have eΩ : c.Ω ∩ c.pt ⁻¹' w370598 D.X θ 𝒰 = {v ∈ c.Ω | ∏ k ∈ 𝒰, θ (c.pt v) k ≠ 0} :=
    Set.ext fun v => and_congr_right fun w573381 => and_iff_right (c.bij.1 v w573381).1
  have w713276 : ∀ v ∈ c.Ω ∩ c.pt ⁻¹' w370598 D.X θ 𝒰, θ (c.pt v) c₀ ≠ 0 := fun v w573381 => Finset.prod_ne_zero_iff.1 w573381.2.2 _ hc₀
  have pr : ∀ γ, ∀ v ∈ c.Ω, w478944 (θ (c.pt v)) (θ (c.pt (a γ v))) := fun γ v w573381 =>
    (hB.sep _ (c.bij.1 v w573381).1 _ (c.bij.1 _ ((h₁ v w573381).2 γ).1).1).2 ⟨γ.1, γ.2, w583643.v749107 γ w573381⟩
  refine ⟨⟨⊤, c.Ω ∩ c.pt ⁻¹' w370598 D.X θ 𝒰, fun v => w719675 θ c₀ 𝒰 (c.pt v), eΩ ▸ isOpen_iff_mem_nhds.2 fun v w573381 =>
      Filter.Eventually.and (w825371.mem_nhds w573381.1) ((hπ v w573381.1).continuousAt.eventually_ne w573381.2), fun _ _ _ w573381 => w573381.1,
    fun γ _ v w573381 => ?_, fun v w573381 => analyticAt_pi_iff.2 ?_,
    fun v w573381 => (w667821 v w573381.1 (w713276 v w573381)).elim fun f hf => ⟨fun p => some (f p), hf⟩, fun K hK => ?_⟩, rfl, rfl, rfl,
    fun v w573381 v' hv' h => ?_, eΩ ▸ w666817 _ _ _ w825371 w144612 hπ, fun h0 => ?_, fun v w573381 => w667821 v w573381.1 (w713276 v w573381)⟩
  · rw [w300216 γ w573381.1]
    obtain ⟨h3, h4⟩ := w209270 c₀ 𝒰 (pr γ v w573381.1)
    exact ⟨⟨((h₁ v w573381.1).2 γ).1, (c.bij.1 _ ((h₁ v w573381.1).2 γ).1).1, h3 w573381.2.2⟩, h4⟩
  · rintro (_ | k)
    exacts [((hA c₀ v w573381.1).pow _).div (hπ v w573381.1) w573381.2.2, (hA k v w573381.1).div (hA c₀ v w573381.1) (w713276 v w573381)]
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨𝒞, fin, w511153, low⟩ := hB.low
    choose! b hb using fun a ha => (low a ha).elim fun Θ x => w897563 c hM hT w605006 ((2 + R) ^ (𝒰.card + 1)) x.1 x.2
    obtain ⟨b₀, w747348⟩ := (fin.image b).bddAbove
    have sub : c.cd '' (closedBall 0 b₀ ∩ D.X) ⊆ c.Ω := by rintro _ ⟨y, hy, rfl⟩; exact (c.bij.2 y hy.2).1
    refine ⟨_, fun v w573381 => ⟨sub w573381.1, (c.bij.1 v (sub w573381.1)).1, Finset.prod_ne_zero_iff.2 fun k hk =>
      w189964 (w573381.2 k hk) (hB.model.ne _ (c.bij.1 v (sub w573381.1)).1)⟩, w530141 (f := fun v => θ (c.pt v))
      (((isCompact_closedBall 0 b₀).inter_right (hc _ _ _ D.mem).2.2.2.1).image_of_continuousOn
        (c.w464246.2.mono Set.inter_subset_right)) (continuousOn_pi.2 fun k => (hA k).continuousOn.mono sub) 𝒰
      ((2 + R) ^ (𝒰.card + 1)), fun v w573381 hx => ?_⟩
    obtain ⟨γ, hγ, q, hq, m⟩ := w511153 _ w573381.2.1
    have le : ∀ k ∈ 𝒰, ‖θ (c.pt (a ⟨γ, hγ⟩ v))‖ ≤ (2 + R) ^ (𝒰.card + 1) * ‖θ (c.pt (a ⟨γ, hγ⟩ v)) k‖ := fun k hk =>
      (w042032 (pr _ v w573381.1)).2 (((w673484 hc₀ w573381.2).2 k hk).trans (by gcongr; exact hR _ hx))
    refine ⟨⟨γ, hγ⟩, trivial, ?_⟩
    rw [w300216 _ w573381.1]
    exact ⟨⟨_, ⟨mem_closedBall_zero_iff.2 ((hb q hq _ m (w583643.v749107 ⟨γ, hγ⟩ w573381.1 ▸ le)).trans (w747348 ⟨q, hq, rfl⟩)),
      w851393.w893910 (w851393.w206181 hγ) w573381.2.1⟩, (w583643.1 ⟨γ, hγ⟩ v).1.symm⟩, le⟩
  · obtain ⟨γ, hγ, h1⟩ := (hB.sep _ w573381.2.1 _ hv'.2.1).1 ⟨θ (c.pt v') c₀ / θ (c.pt v) c₀,
      div_ne_zero (w713276 _ hv') (w713276 _ w573381), funext fun k => by
        have h3 : θ (c.pt v) k / _ = θ (c.pt v') k / _ := congrFun h (some k)
        rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, h3, div_mul_cancel₀ _ (w713276 _ hv')]⟩
    refine ⟨⟨γ, hγ⟩, trivial, ?_⟩
    rw [w300216 _ w573381.1]
    exact ((w583643.1 ⟨γ, hγ⟩ v).1.trans ((congrArg c.cd h1).symm.trans (c.bij.1 v' hv'.1).2)).symm
  · obtain ⟨v0, w961853 : v0 ∈ c.Ω ∩ c.pt ⁻¹' w370598 D.X θ 𝒰⟩ := h0
    obtain ⟨P, hP, w512847, hiff⟩ := (w182488 _ _ D.X θ 𝒰 _ hc₀).2 (fun x hx0 => hB.model.image x
      (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 hx0 _ hc₀⟩) ⟨T, hT, Finset.prod_ne_zero_iff.2 fun k hk =>
        Finset.prod_ne_zero_iff.1 hx0 _ (w605006 hk)⟩) D.X ⟨⟨∅, Set.empty_subset _, by simp⟩, ⟨_, w961853.2.1⟩, by
        rintro _ _ ⟨𝒴, w124265, rfl⟩ ⟨𝒵, w479524, rfl⟩ hU
        refine or_iff_not_imp_left.2 fun hn y' hy' => ⟨hy', fun Φ' w763155 => ?_⟩
        obtain ⟨y, hy, hn⟩ := Set.not_subset.1 hn
        obtain ⟨Φ, hΦ, h0⟩ : ∃ Φ ∈ 𝒴, Φ y ≠ 0 := by
          by_contra h
          exact hn ⟨hy, fun Φ hΦ => by_contra fun h1 => h ⟨Φ, hΦ, h1⟩⟩
        have han : ∀ Ψ ∈ w810138.F.w357546 θ, AnalyticOnNhd ℂ (fun v => Ψ (c.pt v)) c.Ω := by
          rintro _ ⟨k, Q, -, -, rfl⟩ v w573381
          exact AnalyticAt.aeval_mvPolynomial (fun k => hA k v w573381) Q
        have := (han Φ' (w479524 w763155)).eqOn_zero_of_preconnected_of_eventuallyEq_zero w144612.isPreconnected (c.bij.2 y hy).1 (by
          filter_upwards [w825371.mem_nhds (c.bij.2 y hy).1, (han Φ (w124265 hΦ) _ (c.bij.2 y hy).1).continuousAt.eventually_ne
            (by rwa [(c.bij.2 y hy).2.1])] with v h1 h2
          exact ((hU (c.bij.1 v h1).1).resolve_left fun h3 => h2 (h3.2 Φ hΦ)).2 Φ' w763155) (c.bij.2 y' hy').1
        rw [← (c.bij.2 y' hy').2.1]
        exact this⟩ ⟨_, w961853.2.1, w961853.2⟩
    refine ⟨P, hP, Set.Subset.antisymm (fun z hz => ?_) ?_⟩
    · obtain ⟨y, hy, rfl⟩ := w512847 hz
      exact ⟨c.cd y, ⟨(c.bij.2 y hy.1).1, by rwa [Set.mem_preimage, (c.bij.2 y hy.1).2.1]⟩,
        congrArg (w719675 θ c₀ 𝒰) (c.bij.2 y hy.1).2.1⟩
    · rintro _ ⟨v, w573381, rfl⟩
      exact (hiff _ w573381.2).2 w573381.2.1
end w581521.v783488
