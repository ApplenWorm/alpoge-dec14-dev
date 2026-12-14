import P.M45110

noncomputable section

open Metric Set Filter Topology

namespace w439130.w772194.v795747.w989138

variable {M : ℕ}

theorem w794571 {S : Set (v506607 M)} (hS0 : (0 : v506607 M) ∉ S)
    (w961691 : ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S) {u v : v506607 M} (hu : u ∈ S) (w573381 : v ≠ 0)
    (huv : ∀ i j, u i * v j = u j * v i) : v ∈ S := by
  have hu0 : u ≠ 0 := fun h => hS0 (h ▸ hu)
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra w264725
    exact hu0 (funext fun i => not_not.1 fun h => w264725 ⟨i, h⟩)
  have w731994 : v i ≠ 0 := by
    intro w731994
    apply w573381
    funext j
    have h := huv i j
    rw [w731994, mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_left hi
  have heq : v = (v i / u i) • u := by
    funext j
    have h := huv i j
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination h
  rw [heq]
  exact w961691 u hu _ (div_ne_zero w731994 hi)

theorem w806269 {S : Set (v506607 M)} (hS0 : (0 : v506607 M) ∉ S)
    (w961691 : ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S) {F : ℂ → v506607 M}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (w875129 : ∀ z ∈ ball (0 : ℂ) 1, F z ∈ insert 0 S)
    (hloc : ∀ z ∈ ball (0 : ℂ) 1, ∃ E : ℂ → v506607 M, ContinuousAt E z ∧ E z ∈ S ∧
      ∀ᶠ ζ in 𝓝 z, ∀ i j, E ζ i * F ζ j = E ζ j * F ζ i) (h0 : F 0 ≠ 0)
    {r : ℝ} (hr1 : r < 1) :
    ∃ G : ℂ → v506607 M, DifferentiableOn ℂ G (ball 0 r) ∧ (∀ z ∈ ball (0 : ℂ) r, G z ∈ S) ∧
      ∀ z ∈ ball (0 : ℂ) r, F z ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ G z = c • F z := by
  have hFa : AnalyticOnNhd ℂ F (ball 0 1) := hF.analyticOnNhd isOpen_ball
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hnz : ∀ u ∈ ball (0 : ℂ) 1, ∀ᶠ z in 𝓝[≠] u, F z ≠ 0 := by
    intro u hu
    refine (hFa u hu).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun w000881 => h0 ?_
    exact hFa.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 1).isPreconnected hu w000881
      (mem_ball_self one_pos)
  have w926604 : MeromorphicOn F (closedBall 0 r) := fun z hz => (hFa z (hsub hz)).meromorphicAt
  have htop : ∀ u : closedBall (0 : ℂ) r, meromorphicOrderAt F u ≠ ⊤ := by
    intro u htop
    rw [meromorphicOrderAt_eq_top_iff] at htop
    obtain ⟨z, hz⟩ := (htop.and (hnz u (hsub u.2))).exists
    exact hz.2 hz.1
  obtain ⟨g, hga, hgne, w566702⟩ := w926604.extract_zeros_poles htop
    ((MeromorphicOn.divisor F (closedBall 0 r)).finiteSupport (isCompact_closedBall 0 r))
  set P : ℂ → ℂ := ∏ᶠ u, (fun x => x - u) ^ MeromorphicOn.divisor F (closedBall (0 : ℂ) r) u
  have w503237 : ∀ z ∈ ball (0 : ℂ) r,
      ∀ᶠ z' in 𝓝[≠] z, F z' = P z' • g z' ∧ F z' ≠ 0 ∧ F z' ∈ insert 0 S := by
    intro z hz
    have w453528 := ball_subset_closedBall hz
    have h1 := (mem_codiscreteWithin.1 w566702) z w453528
    rw [disjoint_principal_right] at h1
    have h2 : ∀ᶠ z' in 𝓝[≠] z, z' ∈ ball (0 : ℂ) r := nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)
    filter_upwards [h1, h2, hnz z (hsub w453528)] with z' w860464 h2' w977972
    refine ⟨?_, w977972, w875129 z' (hsub (ball_subset_closedBall h2'))⟩
    by_contra w713276
    exact w860464 ⟨ball_subset_closedBall h2', w713276⟩
  refine ⟨g, fun z hz =>
    (hga z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · intro z hz
    have w453528 : z ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hz
    obtain ⟨E, w131366, w695223, w281509⟩ := hloc z (hsub w453528)
    have w783857 : ContinuousAt g z := (hga z w453528).continuousAt
    have w000881 : ∀ i j, ∀ᶠ z' in 𝓝[≠] z, E z' i * g z' j - E z' j * g z' i = 0 := by
      intro i j
      filter_upwards [w503237 z hz, nhdsWithin_le_nhds w281509] with z' hz' hrel
      obtain ⟨he, w713276, -⟩ := hz'
      have hP : P z' ≠ 0 := fun hP => w713276 (by rw [he, hP, zero_smul])
      have h1 := hrel i j
      rw [he] at h1
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      have h2 : P z' * (E z' i * g z' j - E z' j * g z' i) = 0 := by linear_combination h1
      exact (mul_eq_zero.1 h2).resolve_left hP
    refine w794571 hS0 w961691 w695223 (hgne ⟨z, w453528⟩) fun i j => ?_
    have hc : ContinuousAt (fun z' => E z' i * g z' j - E z' j * g z' i) z := by
      have w952469 : ContinuousAt (fun z' => E z' i) z := (continuous_apply i).continuousAt.comp w131366
      have w074646 : ContinuousAt (fun z' => E z' j) z := (continuous_apply j).continuousAt.comp w131366
      have hgi : ContinuousAt (fun z' => g z' i) z := (continuous_apply i).continuousAt.comp w783857
      have w163131 : ContinuousAt (fun z' => g z' j) z := (continuous_apply j).continuousAt.comp w783857
      exact (w952469.mul w163131).sub (w074646.mul hgi)
    have hT : Tendsto (fun z' => E z' i * g z' j - E z' j * g z' i) (𝓝[≠] z) (𝓝 0) :=
      tendsto_const_nhds.congr' (EventuallyEq.symm (w000881 i j))
    have := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hT
    exact sub_eq_zero.1 this
  · intro z hz w164261
    have w453528 : z ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hz
    obtain ⟨i, hi⟩ : ∃ i, g z i ≠ 0 := by
      by_contra w264725
      exact hgne ⟨z, w453528⟩ (funext fun i => not_not.1 fun h => w264725 ⟨i, h⟩)
    have w783857 : ContinuousAt g z := (hga z w453528).continuousAt
    have hFc : ContinuousAt F z := (hFa z (hsub w453528)).continuousAt
    have w498667 : ContinuousAt (fun z' => g z' i) z := (continuous_apply i).continuousAt.comp w783857
    have w032697 : ContinuousAt (fun z' => F z' i) z := (continuous_apply i).continuousAt.comp hFc
    have hgi : ∀ᶠ z' in 𝓝[≠] z, g z' i ≠ 0 := nhdsWithin_le_nhds (w498667.eventually_ne hi)
    set μ : ℂ := F z i / g z i with w795119
    have hT : Tendsto (fun z' => (F z' i / g z' i) • g z') (𝓝[≠] z) (𝓝 (μ • g z)) :=
      ((w032697.div w498667 hi).smul w783857).tendsto.mono_left nhdsWithin_le_nhds
    have hT' : Tendsto F (𝓝[≠] z) (𝓝 (μ • g z)) := by
      refine Tendsto.congr' ?_ hT
      filter_upwards [w503237 z hz, hgi] with z' hz' w778600
      have he := hz'.1
      have h1 : F z' i = P z' * g z' i := by rw [he]; rfl
      show (F z' i / g z' i) • g z' = F z'
      rw [h1, mul_div_assoc, div_self w778600, mul_one, he]
    have w839783 : F z = μ • g z :=
      tendsto_nhds_unique (hFc.tendsto.mono_left nhdsWithin_le_nhds) hT'
    have hμ : μ ≠ 0 := by
      intro hμ
      apply w164261
      rw [w839783, hμ, zero_smul]
    exact ⟨μ⁻¹, inv_ne_zero hμ, by rw [w839783, smul_smul, inv_mul_cancel₀ hμ, one_smul]⟩

end w439130.w772194.v795747.w989138
