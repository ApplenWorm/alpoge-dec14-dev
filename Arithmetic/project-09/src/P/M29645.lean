import P.M37608
import P.M19806

noncomputable section

open Metric Set Filter Topology

namespace w439130.w772194.v290240

variable {N n : ℕ}

private lemma w236775 {k : ℕ} (g : Fin k → v506607 N)
    (hg : LinearIndependent ℂ g) : Function.Surjective (Matrix.of g).mulVecLin := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  have h := Matrix.rank_eq_finrank_span_row (Matrix.of g)
  unfold Matrix.rank at h
  rw [h, Module.finrank_fin_fun]
  exact (finrank_span_eq_card hg).trans (Fintype.card_fin k)

private lemma w703032 {k : ℕ} (P : Fin k → MvPolynomial (Fin N) ℂ) (y : v506607 N) :
    HasStrictFDerivAt (fun z : v506607 N => fun a => MvPolynomial.eval z (P a))
      (LinearMap.toContinuousLinearMap (Matrix.of fun a => w466165 (P a) y).mulVecLin) y := by
  rw [hasStrictFDerivAt_pi']
  intro a
  obtain ⟨L, hL, w980278⟩ := w503190.w028205 (P a) y
  convert hL using 1
  ext v
  simp [w980278, Matrix.mulVec]

private lemma w590817 (C : Cone N n) (χ : v506607 n → v506607 N) (t₀ : v506607 n)
    (hfr : C.w012146 (χ t₀) (w926074 χ t₀)) (dt : v506607 n) : C.v864413 (χ t₀) (fderiv ℂ χ t₀ dt) := by
  intro j
  have hdt : dt = ∑ i, dt i • w984732 i := by
    ext l
    simp [w984732, Pi.single_apply]
  rw [hdt, map_sum, dotProduct_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := hfr.2.1 i.succ j
  simp only [w926074, Fin.cons_succ] at this
  rw [map_smul, dotProduct_smul, this, smul_zero]

theorem w520406 (C : Cone N n) (χ : v506607 n → v506607 N) (t₀ : v506607 n) (hχ : AnalyticAt ℂ χ t₀)
    (hF : ∀ᶠ t in 𝓝 t₀, C.w012146 (χ t) (w926074 χ t)) :
    ∀ W ∈ 𝓝 t₀, ∀ᶠ z in 𝓝[C.w715738] χ t₀, ∃ t ∈ W, ∃ c : ℂ, z = c • χ t := by
  intro W hW
  have hfr : C.w012146 (χ t₀) (w926074 χ t₀) := hF.self_of_nhds
  have hy : χ t₀ ∈ C.w715738 := hfr.1
  obtain ⟨μ, hμ, -⟩ := C.smooth (χ t₀) hy.1 hy.2
  let G : Matrix (Fin C.w492881) (Fin N) ℂ := Matrix.of fun a => w466165 (C.eqn (μ a)) (χ t₀)
  let F : v506607 N → v506607 C.w492881 := fun z a => MvPolynomial.eval z (C.eqn (μ a))
  have w995398 : HasStrictFDerivAt F (LinearMap.toContinuousLinearMap G.mulVecLin) (χ t₀) :=
    w703032 _ _
  obtain ⟨U, hU⟩ := G.mulVecLin.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (w236775 _ hμ))
  have hGU : ∀ w, G.mulVec (U w) = w := fun w => LinearMap.congr_fun hU w
  have w662779 : ∀ v, C.v864413 (χ t₀) v → G.mulVec v = 0 := fun v w573381 => funext fun a => w573381 (μ a)
  have w500833 : C.v864413 (χ t₀) (χ t₀) := by simpa [w926074] using hfr.2.1 0
  have hdt : ∀ dt : v506607 n, fderiv ℂ χ t₀ dt = ∑ i, dt i • fderiv ℂ χ t₀ (w984732 i) := by
    intro dt
    conv_lhs => rw [show dt = ∑ i, dt i • w984732 i by ext l; simp [w984732, Pi.single_apply]]
    simp [map_sum, map_smul]
  let E := ℂ × v506607 n × v506607 C.w492881
  let w409701 : E →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ (v506607 n × v506607 C.w492881)
  let w921388 : E →L[ℂ] v506607 n :=
    (ContinuousLinearMap.fst ℂ (v506607 n) (v506607 C.w492881)).comp (ContinuousLinearMap.snd ℂ ℂ _)
  let w228365 : E →L[ℂ] v506607 C.w492881 :=
    (ContinuousLinearMap.snd ℂ (v506607 n) (v506607 C.w492881)).comp (ContinuousLinearMap.snd ℂ ℂ _)
  let U' : v506607 C.w492881 →L[ℂ] v506607 N := LinearMap.toContinuousLinearMap U
  let Θ : E → v506607 N := fun p => p.1 • χ p.2.1 + U' p.2.2
  let p₀ : E := (1, t₀, 0)
  let w223361 : E →L[ℂ] v506607 N := (fderiv ℂ χ t₀).comp w921388 + w409701.smulRight (χ t₀) + U'.comp w228365
  have hΘ : HasStrictFDerivAt Θ w223361 p₀ := by
    have h2 : HasStrictFDerivAt (fun p : E => χ p.2.1) ((fderiv ℂ χ t₀).comp w921388) p₀ :=
      hχ.hasStrictFDerivAt.comp p₀ w921388.hasStrictFDerivAt
    have h3 : HasStrictFDerivAt Θ
        (w409701 p₀ • (fderiv ℂ χ t₀).comp w921388 + w409701.smulRight (χ p₀.2.1) + U'.comp w228365) p₀ :=
      (w409701.hasStrictFDerivAt.fun_smul h2).add (U'.comp w228365).hasStrictFDerivAt
    refine h3.congr_fderiv ?_
    rw [show w409701 p₀ = 1 from rfl, one_smul]
  have w552982 : ∀ w685942 dt w080424, w223361 (w685942, dt, w080424) = fderiv ℂ χ t₀ dt + w685942 • χ t₀ + U w080424 := by
    intro w685942 dt w080424
    simp only [w223361, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply]
    rfl
  have w182913 : ∀ w685942 dt w080424, G.mulVec (w223361 (w685942, dt, w080424)) = w080424 := by
    intro w685942 dt w080424
    rw [w552982, Matrix.mulVec_add, Matrix.mulVec_add, w662779 _ (w590817 C χ t₀ hfr dt),
      Matrix.mulVec_smul, w662779 _ w500833, hGU]
    simp
  have hinj : Function.Injective w223361 := by
    refine (injective_iff_map_eq_zero w223361).2 ?_
    rintro ⟨w685942, dt, w080424⟩ h
    have hw : w080424 = 0 := by rw [← w182913 w685942 dt w080424, h, Matrix.mulVec_zero]
    subst hw
    rw [w552982, map_zero, add_zero, hdt] at h
    have hsum : ∑ i, (Fin.cons w685942 dt : Fin (n + 1) → ℂ) i • w926074 χ t₀ i = 0 := by
      rw [Fin.sum_univ_succ]
      simpa [w926074, add_comm] using h
    have hz := Fintype.linearIndependent_iff.1 hfr.2.2 _ hsum
    have hc : w685942 = 0 := by simpa using hz 0
    have ht : dt = 0 := funext fun i => by simpa using hz i.succ
    subst hc
    subst ht
    rfl
  have hdim : Module.finrank ℂ E = Module.finrank ℂ (v506607 N) := by
    have := C.dim
    simp only [E, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
    omega
  let e : E ≃L[ℂ] v506607 N :=
    (LinearMap.linearEquivOfInjective (w223361 : E →ₗ[ℂ] v506607 N) hinj hdim).toContinuousLinearEquiv
  have w275417 : HasStrictFDerivAt Θ (e : E →L[ℂ] v506607 N) p₀ := hΘ.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have w933228 : Θ p₀ = χ t₀ := by simp [Θ, p₀]
  have w428092 : map Θ (𝓝 p₀) = 𝓝 (χ t₀) := w933228 ▸ w275417.map_nhds_eq_of_equiv
  let Λ : E → E := fun p => (p.1, p.2.1, F (Θ p))
  have hΛ : HasStrictFDerivAt Λ ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E) p₀ := by
    have w646709 : HasStrictFDerivAt F (LinearMap.toContinuousLinearMap G.mulVecLin) (Θ p₀) := by
      rw [w933228]; exact w995398
    have h := w409701.hasStrictFDerivAt.prodMk (w921388.hasStrictFDerivAt.prodMk (w646709.comp p₀ hΘ))
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨w685942, dt, w080424⟩ => ?_
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, w182913]
    rfl
  let P := hΛ.toOpenPartialHomeomorph Λ
  have hsrc : P.source ∈ 𝓝 p₀ := P.open_source.mem_nhds hΛ.mem_toOpenPartialHomeomorph_source
  have htend : Tendsto (fun p : E => p.2.1) (𝓝 p₀) (𝓝 t₀) := w921388.continuous.tendsto p₀
  have w926297 : ∀ᶠ p in 𝓝 p₀, p ∈ P.source ∧ p.2.1 ∈ W ∧ χ p.2.1 ∈ C.w715738 :=
    (Filter.eventually_of_mem hsrc fun _ h => h).and
      (htend.eventually ((Filter.eventually_of_mem hW fun _ h => h).and (hF.mono fun _ h => h.1)))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 w926297
  have w102701 : Θ '' ball p₀ ε ∈ 𝓝 (χ t₀) := w428092 ▸ image_mem_map (ball_mem_nhds p₀ hε)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [w102701] with z hz hzC
  obtain ⟨⟨c, t, w⟩, hp, rfl⟩ := hz
  have hp' : ((c, t, 0) : E) ∈ ball p₀ ε := by
    rw [mem_ball] at hp ⊢
    refine lt_of_le_of_lt ?_ hp
    simp only [Prod.dist_eq, dist_self, p₀]
    exact max_le_max le_rfl (max_le_max le_rfl dist_nonneg)
  obtain ⟨hs, w475758, w763924⟩ := hball hp
  obtain ⟨hs', -, -⟩ := hball hp'
  have w467343 : Λ (c, t, w) = Λ (c, t, 0) := by
    have h1 : F (Θ (c, t, w)) = 0 := funext fun a => hzC.2 (μ a)
    have h2 : F (Θ (c, t, 0)) = 0 := by
      funext a
      obtain ⟨d, hd⟩ := C.homogeneous (μ a)
      simp only [F, Θ, map_zero, add_zero]
      rw [w503190.v565175 hd, w763924.2 (μ a), mul_zero]
      rfl
    simp only [Λ, h1, h2]
  have heq := P.injOn hs hs' w467343
  have hw : w = 0 := congrArg (fun p : E => p.2.2) heq
  subst hw
  exact ⟨t, w475758, c, by simp [Θ]⟩

end w439130.w772194.v290240
