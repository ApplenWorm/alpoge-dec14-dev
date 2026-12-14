import P.M51216

noncomputable section

open Set Filter Topology Metric

namespace w439130.w705092.w057328
open w772194 (v506607 w142498)
open v746865

private lemma w765794 {g : ℂ → ℂ} (hg : MeromorphicAt g 0) {C : ℝ}
    (hb : ∃ᶠ s in 𝓝[≠] (0 : ℂ), ‖g s‖ ≤ C) : ∃ g' : ℂ → ℂ, AnalyticAt ℂ g' 0 ∧ g =ᶠ[𝓝[≠] 0] g' := by
  rw [← hg.meromorphicOrderAt_nonneg_iff]
  by_contra h
  have ht := tendsto_cobounded_of_meromorphicOrderAt_neg (not_le.1 h)
  rw [← tendsto_norm_atTop_iff_cobounded] at ht
  obtain ⟨s, hs, hs'⟩ := (hb.and_eventually (ht.eventually (eventually_gt_atTop C))).exists
  exact absurd hs (not_le.2 hs')

private lemma w536009 {n : ℕ} {ζ : ℂ → v506607 n}
    (hζ : ∀ i, MeromorphicAt (fun s => ζ s i) 0) {c : v506607 n} {r : ℝ}
    (hb : ∃ᶠ s in 𝓝[≠] (0 : ℂ), ζ s ∈ ball c r) :
    ∃ ζ' : ℂ → v506607 n, AnalyticAt ℂ ζ' 0 ∧ ζ =ᶠ[𝓝[≠] 0] ζ' := by
  have hi : ∀ i, ∃ g' : ℂ → ℂ, AnalyticAt ℂ g' 0 ∧ (fun s => ζ s i) =ᶠ[𝓝[≠] 0] g' := fun i =>
    w765794 (hζ i) (C := ‖c‖ + r) (hb.mono fun s hs => by
      have h1 : ‖ζ s i‖ ≤ ‖ζ s‖ := norm_le_pi_norm (ζ s) i
      have h2 : ‖ζ s‖ ≤ ‖c‖ + ‖ζ s - c‖ := by
        simpa using norm_add_le c (ζ s - c)
      have h3 : ‖ζ s - c‖ < r := by simpa [dist_eq_norm] using hs
      linarith)
  choose g' hg' w566702 using hi
  refine ⟨fun s i => g' i s, AnalyticAt.pi hg', ?_⟩
  exact ((Filter.eventually_all.2 w566702).mono fun s hs => funext hs)

private lemma w369919 (w727006 : v602443) {n : ℕ} {X : Type} [TopologicalSpace X] {V : w166840 X n}
    (hV : V.w169128) {O : Set (v506607 n)} {ι : v506607 n → X} (hι : V.w166675 O ι) {σ : ℂ → X} {ζ : ℂ → v506607 n}
    (hσ : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s ∧ σ s ∈ V.Ω ∧ V.p (σ s) = ζ s ∧ ζ s ∈ O ∧ ContinuousAt ζ s)
    (hf : ∃ᶠ s in 𝓝[≠] (0 : ℂ), σ s = ι (ζ s)) : σ =ᶠ[𝓝[≠] 0] ι ∘ ζ := by
  have : T2Space V.Ω := (w727006.mass n X V hV).1.1
  have hloc := (w727006.w793227 n X V hV).2.2.2.1 O ι hι
  obtain ⟨ε, hε, hD⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hσ)
  set D : Set ℂ := ball 0 ε \ {0} with w134855
  have w767005 : IsOpen D := isOpen_ball.sdiff isClosed_singleton
  have hP : ∀ s ∈ D, ContinuousAt σ s ∧ σ s ∈ V.Ω ∧ V.p (σ s) = ζ s ∧ ζ s ∈ O ∧ ContinuousAt ζ s :=
    fun s hs => hD s hs.1 hs.2
  have w971667 : D ∈ 𝓝[≠] (0 : ℂ) :=
    mem_nhdsWithin.2 ⟨ball 0 ε, isOpen_ball, mem_ball_self hε, fun x hx => ⟨hx.1, hx.2⟩⟩
  have w058356 : IsPreconnected D := by
    have w102701 : (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ioo 0 ε ×ˢ univ) = D := by
      ext s
      constructor
      · rintro ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
        have hn : ‖(t : ℂ) * Complex.exp (θ * Complex.I)‖ = t := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        refine ⟨by simp only [mem_ball, dist_zero_right]; rw [hn]; exact ht.2, fun h0 => ?_⟩
        have w918091 : (t : ℂ) * Complex.exp (θ * Complex.I) = 0 := h0
        rw [w918091, norm_zero] at hn
        linarith [ht.1]
      · rintro ⟨hs, hs0⟩
        refine ⟨(‖s‖, Complex.arg s), ⟨⟨norm_pos_iff.2 hs0, by simpa using hs⟩, mem_univ _⟩, ?_⟩
        exact Complex.norm_mul_exp_arg_mul_I s
    rw [← w102701]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn (by fun_prop))
  set u := {s : ℂ | ∀ᶠ s' in 𝓝 s, σ s' = ι (ζ s')} with w657862
  set v := {s : ℂ | ∀ᶠ s' in 𝓝 s, σ s' ≠ ι (ζ s')} with w826706
  have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
  have w573381 : IsOpen v := isOpen_setOfPred_eventually_nhds
  have huv : Disjoint u v := Set.disjoint_left.2 fun s h1 h2 =>
    (h1.and h2).self_of_nhds.2 (h1.and h2).self_of_nhds.1
  have w000881 : ∀ s ∈ D, ∀ᶠ s' in 𝓝 s, s' ∈ D := fun s hs => w767005.mem_nhds hs
  have w795788 : ∀ s ∈ D, Tendsto σ (𝓝 s) (𝓝[V.Ω] (σ s)) := fun s hs =>
    tendsto_nhdsWithin_iff.2 ⟨(hP s hs).1.tendsto, (w000881 s hs).mono fun s' h => (hP s' h).2.1⟩
  have w062821 : ∀ s ∈ D, Tendsto (ι ∘ ζ) (𝓝 s) (𝓝[V.Ω] (ι (ζ s))) := fun s hs => by
    have hc : ContinuousAt ι (ζ s) := hι.2.1.continuousAt (hι.1.mem_nhds (hP s hs).2.2.2.1)
    refine tendsto_nhdsWithin_iff.2 ⟨(hc.comp (hP s hs).2.2.2.2).tendsto, (w000881 s hs).mono fun s' h => ?_⟩
    exact (hι.2.2 _ (hP s' h).2.2.2.1).1
  have hcover : D ⊆ u ∪ v := by
    intro s hs
    by_cases he : σ s = ι (ζ s)
    · left
      have ht := w795788 s hs
      rw [he] at ht
      filter_upwards [ht.eventually (hloc (ζ s) (hP s hs).2.2.2.1), w000881 s hs] with s' h1 h2
      rw [← (hP s' h2).2.2.1]
      exact h1.symm
    · right
      have ha : σ s ∈ V.Ω := (hP s hs).2.1
      have hb : ι (ζ s) ∈ V.Ω := (hι.2.2 _ (hP s hs).2.2.2.1).1
      have w713276 : (⟨σ s, ha⟩ : V.Ω) ≠ ⟨ι (ζ s), hb⟩ := fun h => he (congrArg Subtype.val h)
      have hd := disjoint_nhds_nhds.2 w713276
      rw [← Filter.disjoint_map Subtype.val_injective, map_nhds_subtype_val, map_nhds_subtype_val] at hd
      obtain ⟨A, hA, B, hB, hAB⟩ := Filter.disjoint_iff.1 hd
      filter_upwards [w795788 s hs hA, w062821 s hs hB] with s' h1 h2 h
      exact Set.disjoint_left.1 hAB h1 (by rw [h]; exact h2)
  obtain ⟨s₀, w333242, w054506⟩ := (hf.and_eventually w971667).exists
  have w551105 : s₀ ∈ u := by
    rcases hcover w054506 with h | h
    · exact h
    · exact absurd w333242 h.self_of_nhds
  have hsub := w058356.subset_left_of_subset_union hu w573381 huv hcover ⟨s₀, w054506, w551105⟩
  filter_upwards [w971667] with s hs using (hsub hs).self_of_nhds

private lemma w078572 (w727006 : v602443) {n N : ℕ} {X : Type} [TopologicalSpace X] {U : w166840 X n}
    (hU : U.w712291) {k : Fin N → X → ℂ} (hk : ∀ γ, U.w418478 (k γ)) (w713276 : ∀ γ, ∃ x ∈ U.Ω, k γ x ≠ 0) :
    U.w418478 (fun x => ∏ γ, k γ x) ∧ ∃ x ∈ U.Ω, ∏ γ, k γ x ≠ 0 := by
  have hml := w727006.w998366 n X U hU.1
  have w721173 := w727006.w793227 n X U hU.1
  suffices h : ∀ s : Finset (Fin N), U.w418478 (fun x => ∏ γ ∈ s, k γ x) ∧ ∃ x ∈ U.Ω, ∏ γ ∈ s, k γ x ≠ 0 from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hU.2.nonempty
    refine ⟨?_, x, hx, by simp⟩
    have h1 := hml.1 1
    simp only [map_one] at h1
    simpa using h1
  | insert a s ha ih =>
    obtain ⟨hP, x₀, hx₀, w708785⟩ := ih
    simp only [Finset.prod_insert ha]
    refine ⟨(hml.2.1 _ _ (hk a) hP).2, ?_⟩
    have w005232 := (w721173.2.2.2.2.2.2.1 hU.2.isPreconnected (k a) (hk a).1 (w713276 a)).1 hx₀
    have hPc := w721173.2.2.2.2.2.1 _ hP.1 x₀ hx₀
    rw [mem_closure_iff_nhdsWithin_neBot] at w005232
    have w000881 : ∀ᶠ x in 𝓝[{x ∈ U.Ω | k a x ≠ 0}] x₀, x ∈ {x ∈ U.Ω | k a x ≠ 0} ∧ ∏ γ ∈ s, k γ x ≠ 0 :=
      Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_mono _ (fun x hx => hx.1) (hPc.eventually (eventually_ne_nhds w708785)))
    obtain ⟨x, ⟨hxU, hxk⟩, hxP⟩ := w000881.exists
    exact ⟨x, hxU, mul_ne_zero hxk hxP⟩

theorem w006895 : w683997 := by
  intro w727006 w586938 n N X _ U T hU hT
  have hS : U.w169128 := hU.1
  have hch : ∀ γ, ∃ h, U.w418478 h ∧ (T γ).V.Ω = {x ∈ U.Ω | h x ≠ 0} ∧
      ∀ i, ∃ f, U.w418478 f ∧ ∀ x ∈ (T γ).V.Ω, (T γ).V.p x i * h x = f x := fun γ => (hT.1 γ).1.2.2.1
  choose k w815056 w643704 hkf using hch
  choose f hfm hfe using hkf
  have w895601 : ∀ γ, ∃ x ∈ U.Ω, k γ x ≠ 0 := fun γ => by
    obtain ⟨x, hx⟩ := (hT.1 γ).1.2.1
    rw [w643704 γ] at hx
    exact ⟨x, hx.1, hx.2⟩
  obtain ⟨w245098, w713276⟩ := w078572 w727006 hU w815056 w895601
  refine ⟨fun x => ∏ γ, k γ x, w245098, w713276, fun σ hσ hfr => ?_⟩
  have w691869 := (w586938 n X U hS).1 σ hσ
  have w000881 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∏ γ, k γ (σ s) ≠ 0 := by
    rcases (w691869.1 _ w245098).eventually_eq_zero_or_eventually_ne_zero with h | h
    · obtain ⟨s, hs, hs'⟩ := (hfr.and_eventually h).exists
      exact absurd hs' hs
    · exact h
  have w660186 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s ∧ σ s ∈ U.Ω ∧ ∀ γ, σ s ∈ (T γ).V.Ω := by
    filter_upwards [w000881, hσ.1] with s hs hs'
    refine ⟨hs'.1, hs'.2, fun γ => ?_⟩
    rw [w643704 γ]
    exact ⟨hs'.2, Finset.prod_ne_zero_iff.1 hs γ (Finset.mem_univ γ)⟩
  obtain ⟨γ, w450980⟩ : ∃ γ, ∃ᶠ s in 𝓝[≠] (0 : ℂ),
      (T γ).V.p (σ s) ∈ ball (T γ).c (T γ).r ∧ (T γ).ι ((T γ).V.p (σ s)) = σ s := by
    by_contra hno
    rw [not_exists] at hno
    have w264725 := Filter.eventually_all.2 fun γ => Filter.not_frequently.1 (hno γ)
    obtain ⟨s, hs, hs'⟩ := (w660186.and w264725).exists
    obtain ⟨γ, hγ⟩ := hT.2 (σ s) hs.2.1 hs.2.2
    exact hs' γ hγ
  set W := (T γ).V with w591657
  have hW : W.w169128 := (hT.1 γ).1.1
  have hr : 0 < (T γ).r := (hT.1 γ).2.1
  have w926604 : ∀ i, MeromorphicAt (fun s => W.p (σ s) i) 0 := fun i => by
    refine ((w691869.1 _ (hfm γ i)).div (w691869.1 _ (w815056 γ))).congr ?_
    filter_upwards [w660186] with s hs
    have w532320 : k γ (σ s) ≠ 0 := by
      have := hs.2.2 γ
      rw [w643704 γ] at this
      exact this.2
    simp only [Pi.div_apply, Function.comp_apply]
    rw [← hfe γ i _ (hs.2.2 γ), mul_div_cancel_right₀ _ w532320]
  obtain ⟨ζ, hζ, w093453⟩ := w536009 w926604 (w450980.mono fun s hs => hs.1)
  have w778929 : ∃ᶠ s in 𝓝[≠] (0 : ℂ), ζ s ∈ ball (T γ).c (T γ).r ∧ (T γ).ι (ζ s) = σ s :=
    (w450980.and_eventually w093453).mono fun s hs => by rw [← hs.2]; exact hs.1
  have w396909 : ζ 0 ∈ closedBall (T γ).c (T γ).r :=
    isClosed_closedBall.mem_of_frequently_of_tendsto (w778929.mono fun s hs => ball_subset_closedBall hs.1)
      (hζ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have w110023 : ζ 0 ∈ ball (T γ).c (2 * (T γ).r) := closedBall_subset_ball (by linarith) w396909
  have w752278 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ s ∈ ball (T γ).c (2 * (T γ).r) ∧ ContinuousAt ζ s :=
    eventually_nhdsWithin_of_eventually_nhds
      ((hζ.continuousAt.eventually_mem (isOpen_ball.mem_nhds w110023)).and
        (hζ.eventually_analyticAt.mono fun s hs => hs.continuousAt))
  have w264725 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s ∧ σ s ∈ W.Ω ∧ W.p (σ s) = ζ s ∧ ζ s ∈ (T γ).v202846 ∧
      ContinuousAt ζ s := by
    filter_upwards [w660186, w093453, w752278] with s hs w671154 hsn
    refine ⟨hs.1, hs.2.2 γ, w671154, ⟨hsn.1, ?_⟩, hsn.2⟩
    rw [← w671154]
    exact hW.2.1 _ (hs.2.2 γ)
  refine ⟨γ, ζ, ⟨hζ, w110023, w264725.mono fun s hs => hs.2.2.2.1⟩, w396909, ?_⟩
  exact w369919 w727006 hW (hT.1 γ).2.2 w264725 (w778929.mono fun s hs => hs.2.symm)

end w439130.w705092.w057328
