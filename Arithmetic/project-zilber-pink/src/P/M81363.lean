import P.M23627
import P.M65389
import P.M89575
import P.M99357

set_option autoImplicit false
noncomputable section
namespace w581521.v783488
open Matrix Complex Filter Topology Metric w810138.w468798 w228282.w468798 MvPolynomial
open w228282.w468798.P (w055843)

theorem w605797 {κ : Type} {n : ℕ} {P : Ideal (MvPolynomial κ ℂ)} {j : Fin n → κ} {q : MvPolynomial κ ℂ}
    (h : ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧
      aeval (Fin.cons q fun a => X (j a) : Fin (n + 1) → MvPolynomial κ ℂ) R ∈ P) :
    w073487 (zeroLocus ℂ P) (fun z => z ∘ j) fun z => eval z q := by
  obtain ⟨R, w669257, h⟩ := h
  refine ⟨finSuccEquiv ℂ n R, (map_ne_zero_iff _ (AlgEquiv.injective _)).2 w669257, fun z hz => ?_⟩
  have w617143 := mem_zeroLocus_iff.1 hz _ h
  rw [w634623, ← eval_eq_eval_mv_eval', ← w617143, comp_aeval_apply, aeval_eq_eval]
  congr 2
  funext a
  refine Fin.cases ?_ (fun a => ?_) a <;> simp
theorem w158800 (w958031 : w006284) (f1 : w459039) (w207706 : w931733) {G : w207321} {m d : Type} [Fintype m] [Fintype d] (U : w369767 G m)
    {P : Ideal (MvPolynomial m ℂ)} (w512847 : zeroLocus ℂ P ⊆ U.x '' U.Ω) (i : d → m) (t1 : w804539 (zeroLocus ℂ P) fun z => z ∘ i)
    (t2 : ∀ j, w073487 (zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) : ∃ (w579066 : d → ℂ) (σ : (d → ℂ) → w541248 G),
    ∀ᶠ w in 𝓝 w579066, AnalyticAt ℂ σ w ∧ σ w ∈ U.Ω ∧ U.x (σ w) ∈ zeroLocus ℂ P ∧ U.x (σ w) ∘ i = w := by
  choose R w669257 hR using t2
  obtain ⟨Q, hQ⟩ := w958031 _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [w669257 j, j.elim])
  have w087246 : ∀ z ∈ zeroLocus ℂ P, ∀ j, w634623 (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j =>
    let ⟨_, _, k⟩ := hQ (.inl j)
    w055843 k (hR j z hz)
  obtain ⟨w579066, σ, w747348, w583709⟩ := w207706 G m _ U Q _ i (by
    simp only [zeroLocus, Set.setOf_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_eq (MvPolynomial.continuous_eval p) continuous_const) w512847 w087246 fun w hw => by
    obtain ⟨z, w617143, w020316⟩ := f1 m _ _ i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩ t1 w087246 w hw
    exact ⟨z, zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus P) w617143, w020316⟩
  exact ⟨w579066, Prod.fst ∘ σ, ((analyticAt_fst.comp w747348).eventually_analyticAt.and w583709).mono fun w h => ⟨h.1, h.2.1.2.1, h.2.2⟩⟩
theorem w857303 (w456038 : w810138.F.v575289) (w475049 : w810138.F.v952115) (w595371 : w810138.F.w738794) (f2 : w367924) {A κ : Type} [Fintype κ] {Y W W' : Set A}
    {θ : A → κ → ℂ} {𝒯} (w097175 : w810138.F.v827334 Y θ 𝒯) (hW : w810138.F.w989219 Y (w810138.F.w357546 θ) W) (hW' : w810138.F.v556251 Y (w810138.F.w357546 θ) W')
    {w223984 : A} {c₀ : κ} {𝒰 : Finset κ} (s2 : c₀ ∈ 𝒰) (hy : w223984 ∈ W ∩ w370598 Y θ 𝒰) (ny : w223984 ∉ W') :
    ∃ j : Fin (w810138.F.dim Y (w810138.F.w357546 θ) W) → κ, w804539 (W ∩ w370598 Y θ 𝒰) (fun x => w810138.F.v343061 θ c₀ x ∘ j) ∧
      (∀ o, w073487 (W ∩ w370598 Y θ 𝒰) (fun x => w810138.F.v343061 θ c₀ x ∘ j) fun x => w719675 θ c₀ 𝒰 x o) ∧
      ∃ R, R ≠ 0 ∧ ∀ x ∈ W ∩ w370598 Y θ 𝒰, x ∈ W' → eval (w810138.F.v343061 θ c₀ x ∘ j) R = 0 := by
  have nz : ∀ x ∈ w370598 Y θ 𝒰, θ x c₀ ≠ 0 := fun x h => Finset.prod_ne_zero_iff.1 h.2 _ s2
  obtain ⟨k, G, hG, g1, g2⟩ : ∃ (k : ℕ) (G : MvPolynomial κ ℂ), G.IsHomogeneous k ∧ (∀ x ∈ W', eval (θ x) G = 0) ∧
      eval (θ w223984) G ≠ 0 := by
    obtain ⟨T, hT, rfl⟩ := hW'
    by_contra z
    refine ny ⟨hy.2.1, fun f hf => by_contra fun h => ?_⟩
    obtain ⟨k, P, hP, -, rfl⟩ := hT hf
    exact z ⟨k, P, hP, fun u hu => hu.2 _ hf, h⟩
  have hr : ∀ x, eval (w810138.F.v343061 θ c₀ x) G = (θ x c₀)⁻¹ ^ k * eval (θ x) G := fun x =>
    (congrArg (eval · G) (funext fun i => div_eq_inv_mul _ _)).trans (v286093.w387345 hG _ _)
  have w044465 : ∀ x, eval (w810138.F.v343061 θ c₀ x) (∏ k ∈ 𝒰, X k) = (∏ k ∈ 𝒰, θ x k) / θ x c₀ ^ 𝒰.card := fun x => by
    simp [w810138.F.v343061, Finset.prod_div_distrib]
  have w153357 : ∀ x ∈ w370598 Y θ 𝒰, eval (w810138.F.v343061 θ c₀ x) (∏ k ∈ 𝒰, X k) ≠ 0 := fun x h =>
    w044465 x ▸ div_ne_zero h.2 (pow_ne_zero _ (nz x h))
  have pr := (((w475049 _ κ _ θ 𝒯 w097175).2 c₀).1 W hW ⟨w223984, hy.1, nz _ hy.2⟩).1
  have rk := (w456038 κ _ pr).1
  rw [← (w595371 _ κ _ θ 𝒯 w097175).2 W c₀ hW ⟨w223984, hy.1, nz _ hy.2⟩] at rk
  generalize w810138.F.dim Y (w810138.F.w357546 θ) W = d at rk ⊢
  obtain ⟨j, hj⟩ := (rk d).1 le_rfl
  have w646542 : ∀ x ∈ W ∩ w370598 Y θ 𝒰, w810138.F.v343061 θ c₀ x ∈ zeroLocus ℂ (w810138.F.w255389 θ c₀ W) := fun x a =>
    mem_zeroLocus_iff.2 fun p hp => mem_vanishingIdeal_iff.1 hp _ ⟨x, ⟨a.1, nz x a.2⟩, rfl⟩
  have t0 : w804539 (W ∩ w370598 Y θ 𝒰) fun x => w810138.F.v343061 θ c₀ x ∘ j := fun R h =>
    hj R ((pr.mem_or_mem (x := ∏ k ∈ 𝒰, X k) (mem_vanishingIdeal_iff.2 (by
      rintro _ ⟨x, a, rfl⟩
      obtain ⟨_, -, rfl⟩ := hW.1
      rw [aeval_eq_eval, map_mul, w044465, eval_rename]
      by_cases z : ∏ k ∈ 𝒰, θ x k = 0
      · rw [z, zero_div, zero_mul]
      · exact mul_eq_zero_of_right _ (h x ⟨a.1, a.1.1, z⟩)))).resolve_left fun e => w153357 _ hy.2 (w646542 _ hy _ e))
  have t2 : ∀ k, w073487 (zeroLocus ℂ (w810138.F.w255389 θ c₀ W)) (fun z => z ∘ j) fun z => z k := fun k => by
    obtain ⟨R, r⟩ := not_forall.1 fun h => d.not_succ_le_self ((rk _).2 ⟨Fin.cons k j, h⟩)
    have e : aeval (Fin.cons (X k) fun a => X (j a) : Fin (d + 1) → MvPolynomial κ ℂ) = rename (R := ℂ) (Fin.cons k j) :=
      algHom_ext fun a => by refine Fin.cases ?_ (fun a => ?_) a <;> simp
    simpa only [eval_X] using w605797 (q := X k) ⟨R, (not_imp.1 r).2, e ▸ (not_imp.1 r).1⟩
  obtain ⟨u1, w780697⟩ := f2 κ d _ j pr (fun R h => t0 R fun x a => h _ (w646542 x a)) t2
  refine ⟨j, t0, ?_, (u1 G fun e => mul_ne_zero (pow_ne_zero _ (inv_ne_zero (nz _ hy.2))) g2 ((hr _).symm.trans
    (w646542 _ hy _ e))).imp fun R h => ⟨h.1, fun x a b => h.2 _ (w646542 x a) (by rw [hr, g1 x b, mul_zero])⟩⟩
  rintro (_ | k)
  · obtain ⟨p, p0, hp⟩ := w605797 (j := j) (q := ∏ k ∈ 𝒰, X k) (w780697 _)
    refine ⟨p.reverse, by simpa using p0, fun x a => ?_⟩
    let _ := invertibleOfNonzero (w153357 x a.2)
    have := (Polynomial.eval₂_reverse_eq_zero_iff _ _ p).2 ((Polynomial.eval₂_eq_eval_map _).trans (hp _ (w646542 x a)))
    beta_reduce at this
    rwa [invOf_eq_inv, w044465, inv_div, Polynomial.eval₂_eq_eval_map] at this
  · exact (t2 k).imp fun _ h => ⟨h.1, fun x a => h.2 _ (w646542 x a)⟩
theorem w779123 {ι d E : Type} [Countable ι] [Nonempty ι] [Fintype d] [TopologicalSpace E] {w579066 : d → ℂ} {p : (d → ℂ) → Prop}
    (h : ∀ᶠ w in 𝓝 w579066, p w) {f : (d → ℂ) → E} {S : ι → Set E} (c : ∀ i, IsClosed (S i))
    (a : ∀ w, p w → ContinuousAt f w ∧ ∃ i, f w ∈ S i) {R : MvPolynomial d ℂ} (w669257 : R ≠ 0) :
    ∃ w i, eval w R ≠ 0 ∧ ∀ᶠ v in 𝓝 w, p v ∧ f v ∈ S i := by
  obtain ⟨r, w575353, b⟩ := nhds_basis_closedBall.eventually_iff.1 h
  obtain ⟨w, ⟨w247127, w187560⟩, w850106⟩ := (dense_iUnion_interior_of_closed (f := fun i => closedBall w579066 r ∩ f ⁻¹' S i ∪ (ball w579066 r)ᶜ)
    (fun i => (ContinuousOn.preimage_isClosed_of_isClosed (fun w m => (a w (b m)).1.continuousWithinAt) isClosed_closedBall
      (c i)).union isOpen_ball.isClosed_compl) (Set.eq_univ_of_forall fun w => Set.mem_iUnion.2 (by
        by_cases m : w ∈ ball w579066 r
        · exact (a w (b (ball_subset_closedBall m))).2.imp fun i k => .inl ⟨ball_subset_closedBall m, k⟩
        · exact ⟨Classical.arbitrary ι, .inr m⟩))).inter_open_nonempty (ball w579066 r ∩ {w | eval w R ≠ 0})
    (isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval R) continuous_const)) (by_contra fun e => w669257
      (MvPolynomial.funext fun w => (congrFun ((AnalyticOnNhd.eval_mvPolynomial R).eq_of_eventuallyEq analyticOnNhd_const
        (mem_of_superset (ball_mem_nhds w579066 w575353) fun v m => by_contra fun z => e ⟨v, m, z⟩)) w).trans (map_zero _).symm))
  obtain ⟨i, k⟩ := Set.mem_iUnion.1 w850106
  exact ⟨w, i, w187560, mem_of_superset (inter_mem (isOpen_ball.mem_nhds w247127) (mem_interior_iff_mem_nhds.1 k)) fun v m =>
    ⟨b (ball_subset_closedBall m.1), (m.2.resolve_right fun z => z m.1).2⟩⟩

theorem v762676 (w456038 : w810138.F.v575289) (w475049 : w810138.F.v952115) (w595371 : w810138.F.w738794) (w958031 : w006284) (f1 : w459039) (f2 : w367924) (w207706 : w931733) (w182488 : w640159) (w589918 : w832119)
    (ub : w803620) : G.w283504 := by
  intro D M κ _ θ 𝒯 hM h3 hB c' W W' c₀ V y hW hW' w131407 h0 _ w511153
  obtain ⟨c, hc⟩ := w589918 D
  obtain ⟨a, ρ, w418446, w193074, w583643, h₁, h₂⟩ := hc M
  obtain ⟨w223984, hy1, ny⟩ := Set.not_subset.1 w131407
  have x1 : w223984 ∈ D.X := by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact hy1.1
  obtain ⟨T, hT, 𝒰, s1, s2, w624511⟩ := v928440 hB.model x1 (h0 w223984 x1 ny)
  obtain ⟨U, -, w976298, hx, -⟩ := ub D c M a ρ w418446 w193074 h₁ h₂ w583643 κ θ 𝒯 hM hB T hT 𝒰 s1 c₀ s2
  obtain ⟨P, -, w512847, hiff⟩ := (w182488 _ _ D.X θ 𝒰 _ s2).2 (fun x hx0 => hB.model.image x
    (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 hx0 _ s2⟩) ⟨T, hT, Finset.prod_ne_zero_iff.2 fun k hk =>
      Finset.prod_ne_zero_iff.1 hx0 _ (s1 hk)⟩) W hW ⟨w223984, hy1, w624511⟩
  obtain ⟨j, t1, t2, R, w669257, hR⟩ := w857303 w456038 w475049 w595371 f2 hB.model hW hW' s2 ⟨hy1, w624511⟩ ny
  generalize w810138.F.dim D.X (w810138.F.w357546 θ) W = d at j t1 t2 R w669257 hR ⊢
  have hxp : ∀ v, U.x v = w719675 θ c₀ 𝒰 (c.pt v) := fun v => by rw [hx]
  obtain ⟨w579066, σ, b⟩ : ∃ (w579066 : Fin d → ℂ) (σ : (Fin d → ℂ) → Fin c.N → ℂ), ∀ᶠ w in 𝓝 w579066, AnalyticAt ℂ σ w ∧ σ w ∈ c.Ω ∧
      c.pt (σ w) ∈ W ∩ w370598 D.X θ 𝒰 ∧ w810138.F.v343061 θ c₀ (c.pt (σ w)) ∘ j = w := by
    obtain ⟨w579066, σ, b⟩ := w158800 w958031 f1 w207706 U (P := P) (fun z hz => by
      obtain ⟨x, h, rfl⟩ := w512847 hz
      exact ⟨c.cd x, w976298 ▸ ⟨(c.bij.2 x h.1).1, by rwa [Set.mem_preimage, (c.bij.2 x h.1).2.1]⟩,
        by rw [hxp, (c.bij.2 x h.1).2.1]⟩) (some ∘ j) (fun R h => t1 R fun x a => h (w719675 θ c₀ 𝒰 x) ((hiff x a.2).2 a.1)) fun o =>
      (t2 o).imp fun _ h => ⟨h.1, fun z hz => by
        obtain ⟨x, k, rfl⟩ := w512847 hz
        exact h.2 x ⟨(hiff x k).1 hz, k⟩⟩
    refine ⟨w579066, σ, b.mono fun w h => ?_⟩
    have k := w976298.subset h.2.1
    rw [hxp] at h
    exact ⟨h.1, k.1, ⟨(hiff _ k.2).1 h.2.2.1, k.2⟩, h.2.2.2⟩
  have : Countable (w427199 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (w473129 D.n) := Units.val_injective.countable
  obtain ⟨w, γ, w247127, w187560⟩ := w779123 b (f := fun w => c.pt (σ w)) (S := fun γ : D.w499190 M => {x | v089970 γ.1⁻¹ x - y ∈ w398963 V})
    (fun γ => (w398963 V).closed_of_finiteDimensional.preimage ((continuous_const.matrix_mulVec continuous_id).sub
      continuous_const)) (fun w h => ⟨(c.w464246.1 _ h.2.1).continuousAt.comp h.1.continuousAt, by
        obtain ⟨γ, k, x, m, e⟩ := w511153 h.2.2.1.1
        exact ⟨⟨γ, k⟩, by rw [Set.mem_setOf_eq, e, ← v286093.w963817, inv_mul_cancel, v286093.v834731]; exact m.2⟩⟩) w669257
  have w850106 := w187560.self_of_nhds.1
  have ev := (show Tendsto (w + ·) (𝓝 0) (𝓝 w) from (continuous_const.add continuous_id).tendsto' _ _ (add_zero w)).eventually w187560
  obtain ⟨A, hA⟩ := c'.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c'.op.2.2.2.1)
  have w723868 := fun v h => c'.bij.2 _ (c.bij.1 v h).1
  refine ⟨γ, γ.2, j, fun τ => c'.cd (c.pt (σ (w + τ))), (((A ∘ₗ c.B.mulVecLin).toContinuousLinearMap.analyticAt _).comp
    (AnalyticAt.comp_of_eq (f := (w + ·)) w850106.1 (analyticAt_const.add analyticAt_id) (add_zero w))).congr
    (ev.mono fun τ h => ?_), ?_⟩
  · exact (congrArg A ((w723868 _ h.1.2.1).2.2.trans (c.co h.1.2.1)).symm).trans (LinearMap.congr_fun hA _)
  simp only [add_zero, (w723868 _ w850106.2.1).2.1]
  refine ⟨(w723868 _ w850106.2.1).1, fun k => w247127 (w850106.2.2.2 ▸ hR _ w850106.2.2.1 k), ev.mono fun τ h => ?_⟩
  rw [(w723868 _ h.1.2.1).2.1]
  exact ⟨⟨h.1.2.2.1.1, _, ⟨v286093.w688049 (w851393.w206181 (inv_mem γ.2)) h.1.2.2.1.2.1, h.2⟩, by
    rw [← v286093.w963817, mul_inv_cancel, v286093.v834731]⟩, fun i => (congrFun h.1.2.2.2 i).trans
      (congrArg (· + τ i) (congrFun w850106.2.2.2 i).symm)⟩

end w581521.v783488
