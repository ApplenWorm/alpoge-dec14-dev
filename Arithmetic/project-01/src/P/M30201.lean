import P.M98322

noncomputable section

open Metric Set Filter Topology

namespace w439130.w772194.v795747

variable {N n : ℕ}

private theorem w599840 {m : ℕ} (M : v506607 N →ₗ[ℂ] v506607 m) :
    Differentiable ℂ fun B : Fin m → v506607 N => (Matrix.of fun a b => M (B b) a).det := by
  have hM : ∀ a b, Differentiable ℂ fun B : Fin m → v506607 N => M (B b) a := fun a b =>
    (differentiable_apply a).comp ((LinearMap.toContinuousLinearMap M).differentiable.comp (differentiable_apply b))
  have w728137 : ∀ (σ : Equiv.Perm (Fin m)) (s : Finset (Fin m)),
      Differentiable ℂ fun B : Fin m → v506607 N => ∏ i ∈ s, M (B i) (σ i) := by
    intro σ s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hM _ _).mul ih
  simp only [Matrix.det_apply, Matrix.of_apply]
  exact Differentiable.fun_sum fun σ _ => (w728137 σ Finset.univ).const_smul _

private theorem w657531 {m : ℕ} (M : v506607 N →ₗ[ℂ] v506607 m)
    {J B : Fin m → v506607 N} (w513829 : (Matrix.of fun a b => M (J b) a).det ≠ 0)
    (hB : ∀ b, B b ∈ Submodule.span ℂ (Set.range J)) :
    LinearIndependent ℂ B ↔ (Matrix.of fun a b => M (B b) a).det ≠ 0 := by
  have key : ∀ A : Fin m → v506607 N,
      LinearIndependent ℂ (fun b => M (A b)) ↔ (Matrix.of fun a b => M (A b) a).det ≠ 0 := by
    intro A
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
    rfl
  have w435797 := (key J).2 w513829
  rw [← key]
  refine ⟨fun hBi => hBi.map ?_, fun h => h.of_comp M⟩
  rw [Submodule.disjoint_def]
  intro v w573381 w975856
  have w087302 : v ∈ Submodule.span ℂ (Set.range J) := Submodule.span_le.2 (Set.range_subset_iff.2 hB) w573381
  obtain ⟨w, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 w087302
  have hsum : ∑ i, w i • M (J i) = 0 := by simpa [map_sum, map_smul] using w975856
  have hw := Fintype.linearIndependent_iff.1 w435797 w hsum
  simp [hw]

private theorem w593482 (w740395 : w889430) (w254772 : w245994) (C : Pair N n)
    {y₀ : v506607 N} (hy₀ : y₀ ∈ C.w715738) :
    ∃ G : v506607 N → ℂ, Differentiable ℂ G ∧ ∀ᶠ y in 𝓝[C.w715738] y₀, (y ∈ C.v668078 ↔ G y ≠ 0) := by
  obtain ⟨-, -, hcone⟩ := w740395 N n C.toCone
  obtain ⟨-, ⟨V, hV⟩, -, w003287, hcover⟩ := hcone y₀ hy₀
  obtain ⟨χ, hχ, w632629, w513829⟩ := w003287 V hV
  have w549795 : χ 0 = y₀ := by simpa [w926074] using congrFun w632629 0
  obtain ⟨⟨c₀, hc₀⟩, -⟩ := w254772 N n C y₀ hy₀
  have w435797 : LinearIndependent ℂ (w926074 χ 0) := w632629 ▸ hV.2.2
  obtain ⟨M, hM⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination ℂ (w926074 χ 0))
    (LinearMap.ker_eq_bot'.2 fun w hw => funext (Fintype.linearIndependent_iff.1 w435797 w
      (by simpa [Fintype.linearCombination_apply] using hw)))
  set Φ : (Fin (n + 1) → v506607 N) → ℂ := fun B => (Matrix.of fun a b => M (B b) a).det with hΦ
  have w469143 : Differentiable ℂ Φ := w599840 M
  have w120671 : Φ (w926074 χ 0) ≠ 0 := by
    have h1 : (Matrix.of fun a b => M (w926074 χ 0 b) a) = 1 := by
      ext a b
      have h := LinearMap.congr_fun hM (Pi.single b 1)
      simp only [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
        LinearMap.id_apply] at h
      simp [h, Matrix.one_apply, Pi.single_apply]
    simp [hΦ, h1]
  have w380577 : ContinuousAt (w926074 χ) 0 := by
    refine continuousAt_pi.2 (Fin.cases ?_ fun j => ?_)
    · simpa [w926074] using hχ.continuousAt
    · simp only [w926074, Fin.cons_succ]
      exact hχ.fderiv.continuousAt.clm_apply continuousAt_const
  have hW : ∀ᶠ t in 𝓝 (0 : v506607 n), Φ (w926074 χ t) ≠ 0 ∧ C.w012146 (χ t) (w926074 χ t) :=
    ((w469143.continuous.continuousAt.comp w380577).eventually_ne w120671).and w513829
  have w752278 := hcover χ 0 hχ w549795 w513829 _ hW
  set F : v506607 N → Fin (n + 1) → v506607 N := fun y => Fin.cons y fun j => v279246 C.field y (c₀ j) with hF
  have w724196 : ∀ p : MvPolynomial (Fin N) ℂ, Differentiable ℂ fun y : v506607 N => MvPolynomial.eval y p :=
    fun p => differentiableOn_univ.1 (AnalyticOnNhd.eval_mvPolynomial p).differentiableOn
  have w995398 : Differentiable ℂ F := by
    refine differentiable_pi.2 (Fin.cases ?_ fun j => ?_)
    · simp [hF]
    · simp only [hF, Fin.cons_succ]
      exact differentiable_pi.2 fun l =>
        Differentiable.fun_sum fun i _ => (differentiable_const _).mul (w724196 _)
  have w483853 : ∀ᶠ y in 𝓝 y₀, LinearIndependent ℂ (C.v157218 y c₀) := by
    have hcont : Continuous fun y => C.v157218 y c₀ := by
      refine continuous_pi (Fin.cases ?_ fun j => ?_)
      · simp only [Pair.v157218, Fin.cons_zero]
        exact continuous_pi fun a => MvPolynomial.continuous_eval _
      · simp only [Pair.v157218, Fin.cons_succ]
        exact continuous_pi fun l =>
          continuous_finsetSum _ fun i _ => continuous_const.mul (MvPolynomial.continuous_eval _)
    exact hcont.continuousAt.eventually hc₀.2.eventually
  refine ⟨fun y => Φ (F y), w469143.comp w995398, ?_⟩
  filter_upwards [w752278, nhdsWithin_le_nhds w483853, self_mem_nhdsWithin] with y ⟨t, ⟨w378312, w261015⟩, c, hyc⟩ hli hy
  have w423081 := C.fibre y hy
  have htan : ∀ b, C.v864413 y (F y b) := by
    refine Fin.cases ?_ fun j => ?_
    · obtain ⟨c', hc', -⟩ := w423081.2.2.2.1
      have h := w423081.1 c'
      rw [hc'] at h
      exact h
    · exact w423081.1 (c₀ j)
  have hc : c ≠ 0 := by
    rintro rfl
    exact hy.1 (by simp [hyc])
  have w477261 : ∀ b, F y b ∈ Submodule.span ℂ (Set.range (w926074 χ t)) := fun b => by
    have h1 : C.v864413 (χ t) (F y b) := by
      have h := ((hcone y hy).1 c⁻¹ (inv_ne_zero hc)).2 _ (htan b)
      have h' : c⁻¹ • y = χ t := by rw [hyc, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rwa [h'] at h
    exact (hcone (χ t) w261015.1).2.2.1 _ w261015 _ h1
  rw [((w254772 N n C y hy).2.1 c₀ ⟨hy, hli⟩).2]
  show C.w012146 y (F y) ↔ Φ (F y) ≠ 0
  rw [← w657531 M w378312 w477261]
  exact ⟨fun h => h.2.2, fun h => ⟨hy, htan, h⟩⟩

private theorem w392614 {f : ℕ → ℂ → ℂ} {z₀ w : ℂ} {ρ m : ℝ} (hρ : 0 < ρ)
    (hf : ∀ᶠ i in atTop, DifferentiableOn ℂ (f i) (closedBall z₀ ρ) ∧ (∀ z ∈ closedBall z₀ ρ, f i z ≠ 0) ∧
      ∀ z ∈ sphere z₀ ρ, m ≤ ‖f i z‖)
    (hlim : Tendsto (fun i => f i z₀) atTop (𝓝 w)) : m ≤ ‖w‖ := by
  refine ge_of_tendsto hlim.norm ?_
  filter_upwards [hf] with i ⟨hd, w713276, hs⟩
  rcases le_or_gt m 0 with hm | hm
  · exact hm.trans (norm_nonneg _)
  have hinv : DiffContOnCl ℂ (fun z => (f i z)⁻¹) (ball z₀ ρ) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z₀ hρ.ne']
    exact hd.inv w713276
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hinv (C := m⁻¹)
    (fun z hz => by
      rw [frontier_ball z₀ hρ.ne'] at hz
      rw [norm_inv]
      exact inv_anti₀ hm (hs z hz))
    (subset_closure (mem_ball_self hρ))
  rw [norm_inv] at hle
  exact (inv_le_inv₀ (norm_pos_iff.2 (w713276 z₀ (mem_closedBall_self hρ.le))) hm).1 hle

private theorem w243105 (w740395 : w889430) (w254772 : w245994)
    (C : Pair N n) {X : ℕ → ℂ → v506607 N} {Y : ℂ → v506607 N} (hX : ∀ i, C.w374000 (X i))
    (hconv : TendstoLocallyUniformlyOn X Y atTop (ball 0 1)) (w948063 : DifferentiableOn ℂ Y (ball 0 1))
    (w851706 : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.w715738) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    (∀ᶠ z in 𝓝 z₀, Y z ∈ C.v668078) ∨ ∀ᶠ z in 𝓝 z₀, Y z ∉ C.v668078 := by
  obtain ⟨G, hG, w135968⟩ := w593482 w740395 w254772 C (w851706 z₀ hz₀)
  obtain ⟨ε, hε, w100275⟩ := Metric.mem_nhdsWithin_iff.1 w135968
  have w776505 : ContinuousAt Y z₀ := w948063.continuousOn.continuousAt (isOpen_ball.mem_nhds hz₀)
  obtain ⟨r', hr', w926603⟩ := Metric.mem_nhds_iff.1
    (Filter.Eventually.and (isOpen_ball.mem_nhds hz₀ : ∀ᶠ z in 𝓝 z₀, z ∈ ball (0 : ℂ) 1)
      (w776505 (ball_mem_nhds (Y z₀) (half_pos hε))))
  set r := r' / 2 with w125413
  have hr : 0 < r := half_pos hr'
  have hsub : ∀ z ∈ closedBall z₀ r, z ∈ ball (0 : ℂ) 1 ∧ Y z ∈ ball (Y z₀) (ε / 2) := fun z hz =>
    w926603 (closedBall_subset_ball (half_lt_self hr') hz)
  have hunif : TendstoUniformlyOn X Y atTop (closedBall z₀ r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hconv _ (fun z hz => (hsub z hz).1)
      (isCompact_closedBall _ _)
  have hiff : ∀ y ∈ C.w715738, dist y (Y z₀) < ε → (y ∈ C.v668078 ↔ G y ≠ 0) := fun y hy hd => w100275 ⟨hd, hy⟩
  have w653991 : ∀ z ∈ closedBall z₀ r, (Y z ∈ C.v668078 ↔ G (Y z) ≠ 0) := fun z hz =>
    hiff _ (w851706 z (hsub z hz).1) ((mem_ball.1 (hsub z hz).2).trans (half_lt_self hε))
  have w310887 : AnalyticAt ℂ (fun z => G (Y z)) z₀ :=
    (hG.comp_differentiableOn w948063).analyticAt (isOpen_ball.mem_nhds hz₀)
  rcases w310887.eventually_eq_zero_or_eventually_ne_zero with h0 | w713276
  · right
    filter_upwards [h0, closedBall_mem_nhds z₀ hr] with z hz hzr
    rw [w653991 z hzr]
    simpa using hz
  left
  suffices w736210 : G (Y z₀) ≠ 0 by
    filter_upwards [(hG.continuous.continuousAt.comp w776505).eventually_ne w736210, closedBall_mem_nhds z₀ hr]
      with z hz hzr
    exact (w653991 z hzr).2 hz
  obtain ⟨δ, hδ, w993013⟩ := Metric.mem_nhdsWithin_iff.1 w713276
  set ρ := min (δ / 2) r with w287924
  have hρ : 0 < ρ := lt_min (half_pos hδ) hr
  have w825584 : ∀ z ∈ sphere z₀ ρ, G (Y z) ≠ 0 := by
    intro z hz
    have hzρ : dist z z₀ = ρ := mem_sphere.1 hz
    refine w993013 ⟨?_, ?_⟩
    · rw [mem_ball, hzρ]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    · intro h
      rw [mem_singleton_iff.1 h, dist_self] at hzρ
      exact hρ.ne hzρ
  have hρr : closedBall z₀ ρ ⊆ closedBall z₀ r := closedBall_subset_closedBall (min_le_right _ _)
  have hcont : ContinuousOn (fun z => ‖G (Y z)‖) (sphere z₀ ρ) :=
    (hG.continuous.comp_continuousOn (w948063.continuousOn.mono fun z hz =>
      (hsub z (hρr (sphere_subset_closedBall hz))).1)).norm
  obtain ⟨w, hw, w220390⟩ := (isCompact_sphere z₀ ρ).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hρ.le) hcont
  set m := ‖G (Y w)‖ with w206037
  have hm : 0 < m := norm_pos_iff.2 (w825584 w hw)
  have w690464 : UniformContinuousOn G (closedBall (Y z₀) ε) :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hG.continuous.continuousOn
  obtain ⟨η, hη, w000836⟩ := Metric.uniformContinuousOn_iff.1 w690464 (m / 2) (half_pos hm)
  have w337904 := Metric.tendstoUniformlyOn_iff.1 hunif (min η (ε / 2)) (lt_min hη (half_pos hε))
  have w036682 : m / 2 ≤ ‖G (Y z₀)‖ := by
    refine w392614 (f := fun i z => G (X i z)) hρ ?_
      ((hG.continuous.tendsto _).comp (hconv.tendsto_at hz₀))
    filter_upwards [w337904] with i hi
    have w598021 : ∀ z ∈ closedBall z₀ r, dist (X i z) (Y z₀) < ε := fun z hz =>
      calc dist (X i z) (Y z₀) ≤ dist (X i z) (Y z) + dist (Y z) (Y z₀) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
          gcongr
          · rw [dist_comm]; exact (hi z hz).trans_le (min_le_right _ _)
          · exact mem_ball.1 (hsub z hz).2
        _ = ε := add_halves ε
    refine ⟨hG.comp_differentiableOn ((hX i).1.mono fun z hz => (hsub z (hρr hz)).1), fun z hz => ?_,
      fun z hz => ?_⟩
    · have w660186 := (hX i).2 z (hsub z (hρr hz)).1
      exact (hiff _ w660186.1 (w598021 z (hρr hz))).1 w660186
    · have hz' := hρr (sphere_subset_closedBall hz)
      have hd : dist (G (Y z)) (G (X i z)) < m / 2 :=
        w000836 _ (mem_closedBall.2 ((mem_ball.1 (hsub z hz').2).le.trans (half_le_self hε.le))) _
          (mem_closedBall.2 (w598021 z hz').le) ((hi z hz').trans_le (min_le_left _ _))
      have w917482 : m ≤ ‖G (Y z)‖ := w220390 hz
      have := norm_sub_norm_le (G (Y z)) (G (X i z))
      rw [← dist_eq_norm] at this
      linarith
  exact norm_pos_iff.1 (lt_of_lt_of_le (half_pos hm) w036682)

theorem w532817 : w710353 := by
  intro w740395 w254772 N n C X Y hX hconv w597482 w096747
  have w948063 : DifferentiableOn ℂ Y (ball 0 1) :=
    hconv.differentiableOn (Eventually.of_forall fun i => (hX i).1) isOpen_ball
  have w851706 : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.w715738 := by
    intro z hz
    refine ⟨w597482 z hz, fun j => ?_⟩
    have h := ((MvPolynomial.continuous_eval (C.eqn j)).tendsto (Y z)).comp (hconv.tendsto_at hz)
    have h0 : ∀ i, MvPolynomial.eval (X i z) (C.eqn j) = 0 := fun i => ((hX i).2 z hz).1.2 j
    simp only [Function.comp_def, h0] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  have w359991 := fun z (hz : z ∈ ball (0 : ℂ) 1) =>
    w243105 w740395 w254772 C hX hconv w948063 w851706 hz
  refine ⟨w948063, fun z hz => ?_⟩
  by_contra w815141
  have w525928 : ∀ᶠ w in 𝓝 z, Y w ∉ C.v668078 := (w359991 z hz).resolve_left fun h => w815141 h.self_of_nhds
  have w224614 : ∀ᶠ w in 𝓝 (0 : ℂ), Y w ∈ C.v668078 :=
    (w359991 0 (mem_ball_self one_pos)).resolve_right fun h => h.self_of_nhds w096747
  obtain ⟨w, -, hwu, hwv⟩ := (convex_ball (0 : ℂ) 1).isPreconnected _ _ (isOpen_setOfPred_eventually_nhds (p := fun w => Y w ∈ C.v668078))
    (isOpen_setOfPred_eventually_nhds (p := fun w => Y w ∉ C.v668078)) (fun z hz => w359991 z hz)
    ⟨0, mem_ball_self one_pos, w224614⟩ ⟨z, hz, w525928⟩
  exact (hwv : ∀ᶠ w in 𝓝 w, Y w ∉ C.v668078).self_of_nhds (hwu : ∀ᶠ w in 𝓝 w, Y w ∈ C.v668078).self_of_nhds

end w439130.w772194.v795747
