import P.M38515
import P.M74168
import P.M72342

set_option autoImplicit false
noncomputable section
namespace w581521.v783488.P
open w810138.w468798 w228282.w468798
open w228282.w468798.P (w372586 w239122 w205458 w899913 w042638 w200661 w055843)
open Matrix Complex Filter Topology Metric
variable {G : w207321} {m : Type} [Fintype m] (U : w369767 G m)

theorem w467199 {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (w052118 G d e)} {Γ : Subgroup (w467740 G)}
    (hS : w925139 h S Γ) (F : w052118 G d e → ℂ) (hA : ∀ p ∈ S, AnalyticAt ℂ F p) (hF : ∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, w468274 γ p.2) = F p)
    (hE : ∀ β, Lift h S β → w623612 fun u => F (β u)) : w073487 S Prod.fst F := by
  obtain ⟨P, P0, hP⟩ := w372586 h (w479701 S F) (w002307 d h hS.ne) (fun w hw => by
    obtain ⟨r, hr, 𝓑, w747348, w583709, w462446⟩ := w539394 hS hF hw
    refine ⟨r, hr, _, w747348.image _, ?_, w462446⟩
    rintro _ ⟨σ, hσ, rfl⟩ x hx
    exact AnalyticAt.comp (g := F) (f := fun y => (y, σ y)) (hA _ ((w583709 σ hσ).2 x hx))
      (analyticAt_id.prod ((w583709 σ hσ).1 x hx))) fun a ha => by
    obtain ⟨𝓑, w747348, w583709, w462446⟩ := w560639 w400463 hS hF ha
    choose! C hC using fun β (hβ : β ∈ 𝓑) => hE β (w583709 β hβ)
    obtain ⟨M, hM⟩ := (w747348.image C).bddAbove
    refine ⟨|M|, fun u u1 w780697 v w573381 => ?_⟩
    obtain ⟨β, hβ, rfl⟩ := w462446 u (by linarith) v w573381
    have := (hM ⟨β, hβ, rfl⟩).trans (le_abs_self M)
    exact (hC β hβ u u1 w780697).trans (mul_le_mul this (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right this (by linarith))) (Real.exp_pos _).le (abs_nonneg M))
  exact ⟨P, P0, fun p hp => hP p.1 (hS.mem p hp).1 _ ⟨p.2, hp, rfl⟩⟩

theorem w364180 (f : w612121 G → m) {v : w541248 G} (w573381 : v ∈ U.Ω) : AnalyticAt ℂ (fun y p => U.x y (f p)) v :=
  AnalyticAt.pi fun p => analyticAt_pi_iff.1 (U.w464246 v w573381) (f p)

theorem w825748 (f : w612121 G → m) {v : w541248 G} (w573381 : v ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v)) : ∃ ψ : w541248 G → w541248 G,
    (∀ᶠ y in 𝓝 v, ψ (fun p => U.x y (f p)) = y) ∧
    ∀ᶠ z in 𝓝 (fun p => U.x v (f p)), AnalyticAt ℂ ψ z ∧ ψ z ∈ U.Ω ∧ (fun p => U.x (ψ z) (f p)) = z := by
  obtain ⟨ψ, a1, a2, a3⟩ := w038181 _ _ v (w364180 U f w573381) hi
  refine ⟨ψ, a2, a1.eventually_analyticAt.and (Filter.Eventually.and ?_ a3)⟩
  exact a1.continuousAt.eventually (U.isOpen.mem_nhds (by rw [a2.self_of_nhds]; exact w573381))

theorem w131620 (fill : w810138.w666576) (f : w612121 G → m) (hc : IsPreconnected U.Ω) {v1} (hv1 : v1 ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1))
    (hx : ∀ j, w073487 U.Ω (fun v p => U.x v (f p)) fun v => U.x v j) : ∃ P, w067645 U P := by
  have mem : ∀ R, R ∈ MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω) ↔ ∀ v ∈ U.Ω, MvPolynomial.eval (U.x v) R = 0 :=
    fun R => by simp [MvPolynomial.mem_vanishingIdeal_iff]
  have pr : (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)).IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).2 fun k => by simpa using (mem _).1 k v1 hv1, fun {a b} k => ?_⟩
    rw [mem, mem, or_iff_not_imp_left]
    intro ha
    obtain ⟨v, w573381, h0⟩ : ∃ v ∈ U.Ω, MvPolynomial.eval (U.x v) a ≠ 0 := by simpa using ha
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun y => MvPolynomial.eval (U.x y) b) (fun y hy => w239122 (U.w464246 y hy) b) hc w573381 ?_
    filter_upwards [(w239122 (U.w464246 v w573381) a).continuousAt.eventually_ne h0, U.isOpen.mem_nhds w573381] with y w223984 y2
    have := (mem _).1 k y y2
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_left w223984
  have sub : U.x '' U.Ω ⊆ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)) :=
    MvPolynomial.zeroLocus_vanishingIdeal_le _
  let e := (Fintype.equivFin (w612121 G)).symm
  refine ⟨_, pr, Set.Subset.antisymm (fun z hz => fill m _ 1 (Fintype.card (w612121 G)) _ pr rfl
    (w239128 m _ _ (f ∘ e) pr (w899913 (ξ := fun z => z ∘ f) (fun R hR => ?_) e)
      fun j => w042638 (ξ := fun z => z ∘ f) ?_ e).2 (fun y hy _ => ?_) ?_ z hz (by simp)) sub⟩
  · obtain ⟨ψ, -, a⟩ := w825748 U f hv1 hi
    refine w200661 (a.mono fun y hy => ?_)
    rw [← hy.2.2]
    exact hR _ (sub ⟨_, hy.2.1, rfl⟩)
  · obtain ⟨P, P0, hP⟩ := hx j
    have ev : ∀ y : m → ℂ, w634623 P (y ∘ f) (y j) = MvPolynomial.eval y
        (P.eval₂ (MvPolynomial.rename f).toRingHom (MvPolynomial.X j)) := fun y => by
      rw [Polynomial.hom_eval₂, w634623, Polynomial.eval_map, MvPolynomial.eval_X]
      congr 1
      ext <;> simp
    refine ⟨P, P0, fun y hy => ?_⟩
    rw [ev]
    refine (MvPolynomial.mem_zeroLocus_iff.1 hy) _ ((mem _).2 fun v w573381 => ?_)
    rw [← ev]
    exact hP v w573381
  · obtain ⟨K, a1, a2, a3⟩ := U.proper _ (isCompact_closedBall y 1)
    have cl := (a2.image_of_continuousOn (U.w464246.continuousOn.mono a1)).isClosed
    refine Set.image_mono a1 (cl.closure_subset_iff.2 ?_
      ((isOpen_ball (x := y) (ε := 1)).inter_closure ⟨mem_ball_self one_pos, hy⟩))
    rintro _ ⟨b, v, w573381, rfl⟩
    obtain ⟨γ, hγ, k⟩ := a3 v w573381 (ball_subset_closedBall b)
    exact ⟨_, k, (U.w050415 γ hγ v w573381).2⟩
  · rintro _ ⟨v, w573381, rfl⟩ -
    let L : (Fin (Fintype.card (w612121 G)) → ℂ) →L[ℂ] w541248 G :=
      ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (e.symm p)
    have hl : ∀ w, HasFDerivAt (fun w => v + L w) L w := fun w => L.hasFDerivAt.const_add v
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
      ((hl 0).continuousAt.eventually (U.isOpen.mem_nhds (by simpa using w573381)))
    refine ⟨fun w => U.x (v + L w), r, hr, by simp, fun w hw =>
      ((U.w464246 _ (hb w hw)).differentiableAt.comp w (hl w).differentiableAt).differentiableWithinAt, ?_,
      fun w hw => ⟨_, hb w hw, rfl⟩⟩
    have d1 := (U.w464246 v w573381).differentiableAt.hasFDerivAt
    have d2 : HasFDerivAt (fun w => U.x (v + L w)) ((fderiv ℂ U.x v).comp L) 0 :=
      HasFDerivAt.comp (g := U.x) 0 (by simpa using d1) (hl 0)
    obtain ⟨f', w674330⟩ := U.w729444 v w573381
    have d3 := ((ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : m => ℂ)
      (f' p)).hasFDerivAt.comp v d1).fderiv
    rw [show fderiv ℂ (fun y p => U.x y (f' p)) v = _ from d3] at w674330
    rw [d2.fderiv]
    intro a b k
    have w456038 : fderiv ℂ U.x v (L a) = fderiv ℂ U.x v (L b) := k
    have w475049 : L a = L b := w674330 (by simp only [ContinuousLinearMap.comp_apply, w456038])
    funext i
    simpa [L] using congrFun w475049 (e i)

theorem w479509 {P} (f : w612121 G → m) (w512847 : w067645 U P) (hc : IsPreconnected U.Ω) {v1} (hv1 : v1 ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1)) {φ} (hφ : AnalyticOnNhd ℂ φ U.Ω)
    (hinv : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (w177209 γ v) = φ v) (ht : w733139 U φ) : w073487 U.Ω (fun v p => U.x v (f p)) φ := by
  choose R w669257 hR using w846424 w711412 w067246 w887767 w239128 w870576 G m U P f w512847
  obtain ⟨Q, hQ⟩ := w067246 _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [w669257 j, j.elim])
  have w333840 : ∀ p ∈ w364208 U Q, w897359 U Q p.1 p.2 := fun p ⟨σ, _, a, b⟩ => a ▸ b.self_of_nhds
  obtain ⟨T, w744651, hT⟩ := w467199 (w229680 G m _ Empty U Q) (fun p => φ p.2.1)
    (fun p hp => AnalyticAt.comp (g := φ) (f := fun p : w052118 G (w612121 G) Empty => p.2.1) (hφ _ (w333840 p hp).2.1)
      (analyticAt_fst.comp analyticAt_snd))
    (fun γ hγ p hp => hinv γ hγ _ (w333840 p hp).2.1) fun β hβ => ht _ (v485831 G m _ Empty U Q _ β w333840 hβ).1
  refine ⟨Polynomial.C Q.h * T, mul_ne_zero (Polynomial.C_ne_zero.2 Q.ne) w744651,
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun v => w634623 (Polynomial.C Q.h * T) (fun p => U.x v (f p)) (φ v))
      (fun v w573381 => w205458 (w364180 U f w573381) (hφ v w573381) _) hc hv1 ?_⟩
  obtain ⟨ψ, a1, a2⟩ := w825748 U f hv1 hi
  filter_upwards [a1, (w364180 U f hv1).continuousAt.eventually a2.eventually_nhds] with v w747348 w583709
  simp only [w634623, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, Pi.zero_apply,
    mul_eq_zero, or_iff_not_imp_left]
  intro h0
  refine hT (fun p => U.x v (f p), v, Empty.elim) ⟨fun w => (ψ w, Empty.elim),
    w583709.self_of_nhds.1.prod analyticAt_const, by simp only [w747348], ?_⟩
  filter_upwards [w583709, (MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne h0] with w c1 c2
  refine ⟨c2, c1.2.1, ?_⟩
  rintro (j | j)
  · obtain ⟨_, _, k⟩ := hQ (.inl j)
    have := hR j _ c1.2.1
    simp only [c1.2.2] at this
    exact w055843 k this
  · exact j.elim

theorem w279251 (fill : w810138.w666576) : w175273.w447751 := by
  intro G m _ U P Λ φ w512847 hc le w379032 w464246 inv ht
  obtain ⟨v, w573381⟩ : U.Ω.Nonempty := Set.nonempty_iff_ne_empty.2 fun e => w512847.1.ne_top (Ideal.radical_eq_top.1 (by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ), w512847.2, e, Set.image_empty, MvPolynomial.vanishingIdeal_empty]))
  obtain ⟨f, hf⟩ := U.w729444 v w573381
  let V : w369767 G m := ⟨Λ, U.Ω, U.x, U.isOpen, fun γ h => U.w795163 γ (le h), fun γ h => U.w050415 γ (le h), U.w464246, U.w729444, fun K k => by
    obtain ⟨K', a, b, c⟩ := U.proper K k
    refine ⟨⋃ q : U.Γ ⧸ Λ.subgroupOf U.Γ, w177209 (q.out⁻¹).1 '' K', Set.iUnion_subset fun q => Set.image_subset_iff.2 fun y h =>
      (U.w050415 _ (q.out⁻¹).2 y (a h)).1, isCompact_iUnion fun q => b.image_of_continuousOn fun y h =>
        ((w345179 G y).2 _ (U.w795163 _ (q.out⁻¹).2 y (a h))).1.continuousAt.continuousWithinAt, fun y h h' => ?_⟩
    obtain ⟨γ, i, j⟩ := c y h h'
    obtain ⟨s, e⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf U.Γ) ⟨γ, i⟩
    refine ⟨_, Λ.inv_mem s.2, Set.mem_iUnion.2 ⟨QuotientGroup.mk ⟨γ, i⟩, _, j, ?_⟩⟩
    rw [← (((w345179 G y).2 γ (U.w795163 γ i y h)).2.2.2 _).2, e]
    simp⟩
  let V' : w369767 G (Option m) := ⟨Λ, U.Ω, fun v o => o.elim (φ v) (U.x v), U.isOpen, V.w795163, fun γ h y i =>
    ⟨(V.w050415 γ h y i).1, by rw [inv γ h y i, (U.w050415 γ (le h) y i).2]⟩, fun y i => analyticAt_pi_iff.2
      (Option.rec (w464246 y i) (analyticAt_pi_iff.1 (U.w464246 y i))), fun y i => (U.w729444 y i).elim fun f h => ⟨some ∘ f, h⟩, fun K k =>
    (V.proper _ (k.image (continuous_pi fun j => continuous_apply (some j)))).imp fun _ h =>
      ⟨h.1, h.2.1, fun y i j => h.2.2 y i ⟨_, j, rfl⟩⟩⟩
  exact ⟨V', rfl, rfl, rfl, w131620 V' fill (some ∘ f) hc w573381 hf
    (Option.rec (w479509 V f w512847 hc w573381 hf w464246 inv ht) (w846424 w711412 w067246 w887767 w239128 w870576 G m U P f w512847))⟩
end w581521.v783488.P
