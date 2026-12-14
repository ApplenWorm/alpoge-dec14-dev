import P.M45309
import P.M40155

noncomputable section

namespace w439130.w705092.w541206.w676963

open v476208 (v174840)
open w823593 (w335791 w961126)
open v476208 (v174840)
open w823593 (w335791 w961126)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace w839229

theorem w421963 (r : ℝ) : IsPreconnected (ball (0 : ℂ) r \ {0}) := by
  have h : ball (0 : ℂ) r \ {0} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioo 0 r ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨hz, w333658⟩
      exact ⟨(‖z‖, z.arg), ⟨⟨norm_pos_iff.2 w333658, mem_ball_zero_iff.1 hz⟩, trivial⟩,
        Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨t, θ⟩, ⟨⟨w846707, w592256⟩, -⟩, rfl⟩
      show (t : ℂ) * Complex.exp (θ * Complex.I) ∈ ball (0 : ℂ) r \ {0}
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos w846707, mul_one]
        exact w592256
      · simp only [mem_singleton_iff, mul_eq_zero, Complex.ofReal_eq_zero, Complex.exp_ne_zero,
          or_false]
        exact w846707.ne'
  rw [h]
  refine (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  exact (Complex.continuous_ofReal.comp continuous_fst).mul (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))

theorem w763566 {F : ℂ → ℂ} {r : ℝ} (hF : AnalyticOnNhd ℂ F (ball 0 r \ {0}))
    (h0 : F =ᶠ[𝓝[≠] 0] 0) : EqOn F 0 (ball 0 r \ {0}) := by
  rcases le_or_gt r 0 with hr | hr
  · intro z hz
    exact absurd (mem_ball_zero_iff.1 hz.1) (by linarith [norm_nonneg z])
  obtain ⟨δ, hδ, hsub⟩ :=
    Metric.mem_nhdsWithin_iff.1 (show {x | F x = (0 : ℂ → ℂ) x} ∈ 𝓝[≠] (0 : ℂ) from h0)
  have hz₀ : ∀ ρ : ℝ, 0 < ρ → ((ρ / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ \ {0} := by
    intro ρ h
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos h)]
      linarith
    · simp only [mem_singleton_iff, Complex.ofReal_eq_zero]
      exact (half_pos h).ne'
  have hm := hz₀ _ (lt_min hδ hr)
  refine hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero (w421963 r)
    ⟨ball_subset_ball (min_le_right δ r) hm.1, hm.2⟩ ?_
  refine Filter.eventually_of_mem ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hm) ?_
  intro z hz
  exact hsub ⟨ball_subset_ball (min_le_left δ r) hz.1, hz.2⟩

theorem w090274 {F g : ℂ → ℂ} {r : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 r \ {0})) (hg : AnalyticAt ℂ g 0)
    (hFg : F =ᶠ[𝓝[≠] 0] g) : DifferentiableOn ℂ (Function.update F 0 (g 0)) (ball 0 r) := by
  intro z hz
  by_cases w333658 : z = 0
  · subst w333658
    refine (hg.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [eventually_nhdsWithin_iff.1 hFg] with x hx
    by_cases hx0 : x = 0
    · subst hx0
      simp
    · rw [Function.update_of_ne hx0]
      exact hx hx0
  · have hU : ball (0 : ℂ) r \ {0} ∈ 𝓝 z :=
      (isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz, w333658⟩
    have hd : DifferentiableAt ℂ F z := (hF z ⟨hz, w333658⟩).differentiableAt hU
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [eventually_ne_nhds w333658] with x hx
    rw [Function.update_of_ne hx]

theorem w841653 {n : ℕ} (f : Fin n → ℂ → ℂ) (z : ℂ) (hf : ∀ i, AnalyticAt ℂ (f i) z)
    (p : MvPolynomial (Fin n) ℚ) :
    AnalyticAt ℂ (MvPolynomial.eval₂Hom (algebraMap ℚ (ℂ → ℂ)) f p) z := by
  refine MvPolynomial.induction_on (motive := fun p =>
    AnalyticAt ℂ (MvPolynomial.eval₂Hom (algebraMap ℚ (ℂ → ℂ)) f p) z) p
    (fun a => ?_) (fun p q hp hq => ?_) (fun p i hp => ?_)
  · rw [MvPolynomial.eval₂Hom_C]
    exact (analyticAt_const : AnalyticAt ℂ (fun _ => algebraMap ℚ ℂ a) z)
  · rw [map_add]
    exact hp.add hq
  · rw [map_mul, MvPolynomial.eval₂Hom_X']
    exact hp.mul (hf i)

theorem w480082 {n : ℕ} {K : Type} [Field K] (ι : K →+* Germ (𝓝[≠] (0 : ℂ)) ℂ)
    (ψ : MvPolynomial (Fin n) ℚ →+* K) (f : Fin n → ℂ → ℂ)
    (hf : ∀ i, ι (ψ (MvPolynomial.X i)) = f i) (p : MvPolynomial (Fin n) ℚ) :
    ι (ψ p) = (MvPolynomial.eval₂Hom (algebraMap ℚ (ℂ → ℂ)) f p : ℂ → ℂ) := by
  have h : ι.comp ψ =
      (Germ.coeRingHom _).comp (MvPolynomial.eval₂Hom (algebraMap ℚ (ℂ → ℂ)) f) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · exact RingHom.congr_fun (RingHom.ext_rat ((ι.comp ψ).comp MvPolynomial.C)
        (((Germ.coeRingHom _).comp
          (MvPolynomial.eval₂Hom (algebraMap ℚ (ℂ → ℂ)) f)).comp MvPolynomial.C)) a
    · rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', hf i]
      rfl
  exact RingHom.congr_fun h p

end w839229

theorem w839229 : w982958 := by
  classical
  intro G S hS
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    ((Subalgebra.fg_iff_finiteType S).1 hS)
  have hrep : ∀ x : G.K, ∃ f : ℂ → ℂ, G.ι x = f := fun x =>
    Filter.Germ.inductionOn (G.ι x) (p := fun g => ∃ f : ℂ → ℂ, g = f) (fun f => ⟨f, rfl⟩)
  choose f hf using fun i : Fin n => hrep (φ (MvPolynomial.X i) : G.K)
  have w926604 : ∀ i, ∀ᶠ z in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ (f i) z := fun i =>
    ((G.range (f i)).1 ⟨_, hf i⟩).eventually_analyticAt
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1
    (show {z | ∀ i, AnalyticAt ℂ (f i) z} ∈ 𝓝[≠] (0 : ℂ) from Filter.eventually_all.2 w926604)
  set Ψ := MvPolynomial.eval₂Hom (algebraMap ℚ (ℂ → ℂ)) f with hΨ
  have w356684 : ∀ p, AnalyticOnNhd ℂ (Ψ p) (ball 0 r \ {0}) := fun p z hz =>
    w839229.w841653 f z (hsub ⟨hz.1, hz.2⟩) p
  have w732136 : ∀ p, G.ι (φ p : G.K) = (Ψ p : ℂ → ℂ) := fun p =>
    w839229.w480082 G.ι (S.val.comp φ).toRingHom f hf p
  have w117673 : ((r / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r \ {0} := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      linarith
    · simp only [mem_singleton_iff, Complex.ofReal_eq_zero]
      exact (half_pos hr).ne'
  let pt : ℂ → ℂ := fun s => if s ∈ ball (0 : ℂ) r \ {0} then s else ((r / 2 : ℝ) : ℂ)
  have w167635 : ∀ s, pt s ∈ ball (0 : ℂ) r \ {0} := by
    intro s
    by_cases hs : s ∈ ball (0 : ℂ) r \ {0}
    · simp only [pt, hs, ↓reduceIte]
    · simp only [pt, hs, ↓reduceIte]
      exact w117673
  have w575759 : ∀ s ∈ ball (0 : ℂ) r \ {0}, pt s = s := fun s hs => by
    simp only [pt, hs, ↓reduceIte]
  have w441061 : ∀ s, RingHom.ker φ.toRingHom ≤
      RingHom.ker ((Pi.evalRingHom (fun _ : ℂ => ℂ) (pt s)).comp Ψ) := by
    intro s p hp
    rw [RingHom.mem_ker] at hp ⊢
    have hp0 : (φ p : G.K) = 0 := by
      rw [show φ p = 0 from hp]
      rfl
    have hc : ((Ψ p : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) = ((0 : ℂ → ℂ) : Germ _ ℂ) := by
      rw [← w732136 p, hp0, map_zero]
      rfl
    exact w839229.w763566 (w356684 p) (Germ.coe_eq.1 hc) (w167635 s)
  let e : ℂ → S →+* ℂ := fun s => (φ.toRingHom.liftOfSurjective hφ) ⟨_, w441061 s⟩
  have he : ∀ s p, e s (φ p) = Ψ p (pt s) := fun s p =>
    RingHom.liftOfSurjective_comp_apply φ.toRingHom hφ ⟨_, w441061 s⟩ p
  refine ⟨r, hr, e, fun a => ?_⟩
  obtain ⟨p, rfl⟩ := hφ a
  have heq : EqOn (fun s => e s (φ p)) (Ψ p) (ball 0 r \ {0}) := by
    intro s hs
    show e s (φ p) = Ψ p s
    rw [he, w575759 s hs]
  have hdiff : DifferentiableOn ℂ (fun s => e s (φ p)) (ball 0 r \ {0}) :=
    (w356684 p).differentiableOn.congr heq
  have hg : G.ι (φ p : G.K) = ((fun s => e s (φ p) : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) := by
    rw [w732136 p]
    exact Germ.coe_eq.2 (Filter.eventuallyEq_of_mem
      (sdiff_mem_nhdsWithin_compl (ball_mem_nhds 0 hr) {0}) heq.symm)
  refine ⟨hdiff, hg, fun h => ?_⟩
  obtain ⟨g, w230962, hga⟩ := (G.mem _).1 h
  rw [G.value ⟨_, h⟩ g w230962 hga]
  exact w839229.w090274 hdiff w230962 (Germ.coe_eq.1 (hg.symm.trans hga))

end w439130.w705092.w541206.w676963
