import Mathlib
import P.M07053

set_option autoImplicit false

namespace w581521.w569026

open Complex Metric Filter Topology Set

section w472368
variable {e : ℕ}

theorem w416667 {B : Set (Fin e → ℂ)} (hB : Convex ℝ B) (y w : Fin e → ℂ) :
    Convex ℝ {t : ℂ | y + t • w ∈ B} := by
  intro t₁ h₁ t₂ h₂ a b ha hb hab
  have h := hB h₁ h₂ ha hb hab
  have h2 : y + (a • t₁ + b • t₂) • w = a • (y + t₁ • w) + b • (y + t₂ • w) := by
    calc y + (a • t₁ + b • t₂) • w = (a + b) • y + (a • (t₁ • w) + b • (t₂ • w)) := by
          rw [hab, one_smul, add_smul, smul_assoc, smul_assoc]
      _ = a • (y + t₁ • w) + b • (y + t₂ • w) := by rw [smul_add, smul_add, add_smul]; abel
  show y + (a • t₁ + b • t₂) • w ∈ B
  rw [h2]; exact h

theorem w294043 {g : (Fin e → ℂ) → ℂ} {B : Set (Fin e → ℂ)} (w020163 : IsOpen B) (hBc : Convex ℝ B)
    (hg : DifferentiableOn ℂ g B) {y z : Fin e → ℂ} (hy : y ∈ B) (hz : z ∈ B)
    (h0 : ∀ᶠ u in 𝓝 y, g u = 0) : g z = 0 := by
  have hcont : Continuous fun t : ℂ => y + t • (z - y) := continuous_const.add (continuous_id.smul continuous_const)
  have w767005 : IsOpen {t : ℂ | y + t • (z - y) ∈ B} := w020163.preimage hcont
  have w058356 : IsPreconnected {t : ℂ | y + t • (z - y) ∈ B} := (w416667 hBc y (z - y)).isPreconnected
  have hφ : DifferentiableOn ℂ (fun t : ℂ => g (y + t • (z - y))) {t : ℂ | y + t • (z - y) ∈ B} :=
    hg.comp ((differentiable_const _).add (differentiable_id.smul_const _)).differentiableOn (fun t ht => ht)
  have w997120 : (0 : ℂ) ∈ {t : ℂ | y + t • (z - y) ∈ B} := by simp [hy]
  have w314645 : (1 : ℂ) ∈ {t : ℂ | y + t • (z - y) ∈ B} := by simp [hz]
  have w000881 : (fun t : ℂ => g (y + t • (z - y))) =ᶠ[𝓝 0] 0 := by
    have ht : Tendsto (fun t : ℂ => y + t • (z - y)) (𝓝 0) (𝓝 y) := by
      have := hcont.tendsto 0
      simpa using this
    exact ht.eventually h0
  have := (hφ.analyticOnNhd w767005).eqOn_zero_of_preconnected_of_eventuallyEq_zero w058356 w997120 w000881 w314645
  simpa using this

theorem w589167 {Ω : Set (Fin e → ℂ)} {g : (Fin e → ℂ) → ℂ} (w976298 : IsOpen Ω) (w214777 : IsPreconnected Ω)
    (hg : DifferentiableOn ℂ g Ω) (w713276 : ∃ x ∈ Ω, g x ≠ 0) : ∀ x ∈ Ω, ∃ᶠ y in 𝓝 x, g y ≠ 0 := by
  intro x₁ hx₁
  by_contra hcon
  rw [not_frequently] at hcon
  simp only [ne_eq, not_not] at hcon
  have w755786 : IsOpen {x : Fin e → ℂ | ∀ᶠ y in 𝓝 x, g y = 0} := isOpen_setOfPred_eventually_nhds
  have hsub : Ω ⊆ {x : Fin e → ℂ | ∀ᶠ y in 𝓝 x, g y = 0} := by
    refine w214777.subset_of_closure_inter_subset w755786 ⟨x₁, hx₁, hcon⟩ ?_
    rintro x ⟨hxc, w535796⟩
    obtain ⟨r, hr, w364325⟩ := Metric.isOpen_iff.1 w976298 x w535796
    obtain ⟨y, hyA, hyx⟩ := Metric.mem_closure_iff.1 hxc r hr
    have w264725 : ∀ z ∈ ball x r, g z = 0 := fun z hz =>
      w294043 isOpen_ball (convex_ball x r) (hg.mono w364325) (by rw [mem_ball, dist_comm]; exact hyx) hz hyA
    exact Filter.eventually_of_mem (ball_mem_nhds x hr) w264725
  obtain ⟨x₀, hx₀, w553681⟩ := w713276
  exact w553681 (hsub hx₀).self_of_nhds

theorem w629981 {φ ψ : ℂ → ℂ} {R ρ : ℝ} (hρ : 0 < ρ) (w887066 : ρ < R) (hφ : DifferentiableOn ℂ φ (ball 0 R))
    (hψ : DifferentiableOn ℂ ψ (ball 0 R)) (w774950 : ψ 0 ≠ 0) (w825584 : ∀ t ∈ sphere (0:ℂ) ρ, ψ t ≠ 0)
    (hb : ∀ t ∈ ball (0:ℂ) R, ∃ C : ℝ, ∀ᶠ s in 𝓝 t, ‖φ s‖ ≤ C * ‖ψ s‖) :
    ((2 * (Real.pi : ℂ) * I))⁻¹ • (∮ t in C(0, ρ), t⁻¹ • (φ t / ψ t)) = φ 0 / ψ 0 := by
  classical
  have w221876 : 0 < R := hρ.trans w887066
  have han : AnalyticOnNhd ℂ ψ (ball 0 R) := hψ.analyticOnNhd isOpen_ball
  have hiso : ∀ t ∈ ball (0:ℂ) R, ∀ᶠ s in 𝓝[≠] t, ψ s ≠ 0 := fun t ht => by
    rcases (han t ht).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0:ℂ) R).isPreconnected ht h
        (mem_ball_self w221876)
      exact w774950 (by simpa using this)
    · exact h
  obtain ⟨H, hH⟩ : ∃ H : ℂ → ℂ, ∀ t, H t = if ψ t = 0 then limUnder (𝓝[≠] t) (fun s => φ s / ψ s)
      else φ t / ψ t := ⟨_, fun t => rfl⟩
  have w830699 : DifferentiableOn ℂ H (ball 0 R) := by
    intro t ht
    have hto : ball (0:ℂ) R ∈ 𝓝 t := isOpen_ball.mem_nhds ht
    by_cases w032352 : ψ t = 0
    · obtain ⟨C, hC⟩ := hb t ht
      have w000881 : ∀ᶠ s in 𝓝 t, (s ≠ t → ψ s ≠ 0) ∧ ‖φ s‖ ≤ C * ‖ψ s‖ ∧ s ∈ ball (0:ℂ) R :=
        ((eventually_nhdsWithin_iff.1 (hiso t ht)).and (hC.and hto)).mono fun s hs => ⟨hs.1, hs.2.1, hs.2.2⟩
      obtain ⟨ε, hε, w335074⟩ := Metric.eventually_nhds_iff_ball.1 w000881
      have hdiff : DifferentiableOn ℂ (fun s => φ s / ψ s) (ball t ε \ {t}) := fun s hs => by
        have h1 := w335074 s hs.1
        have hst : s ≠ t := hs.2
        have w048101 : ball (0:ℂ) R ∈ 𝓝 s := isOpen_ball.mem_nhds h1.2.2
        exact ((hφ.differentiableAt w048101).div (hψ.differentiableAt w048101) (h1.1 hst)).differentiableWithinAt
      have hbdd : BddAbove (norm ∘ (fun s => φ s / ψ s) '' (ball t ε \ {t})) := by
        refine ⟨C, ?_⟩
        rintro _ ⟨s, hs, rfl⟩
        have h1 := w335074 s hs.1
        simp only [Function.comp, norm_div]
        exact (div_le_iff₀ (norm_pos_iff.2 (h1.1 hs.2))).2 h1.2.1
      have w974735 := Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds t hε) hdiff hbdd
      have heq : H =ᶠ[𝓝 t] Function.update (fun s => φ s / ψ s) t (limUnder (𝓝[≠] t) (fun s => φ s / ψ s)) := by
        filter_upwards [ball_mem_nhds t hε] with s hs
        by_cases hst : s = t
        · subst hst; rw [hH, if_pos w032352, Function.update_self]
        · have h1 := w335074 s hs
          rw [hH, if_neg (h1.1 hst), Function.update_of_ne hst]
      exact ((w974735.differentiableAt (ball_mem_nhds t hε)).congr_of_eventuallyEq heq).differentiableWithinAt
    · have w713276 : ∀ᶠ s in 𝓝 t, ψ s ≠ 0 := (hψ.continuousOn.continuousAt hto).eventually_ne w032352
      have heq : H =ᶠ[𝓝 t] fun s => φ s / ψ s := w713276.mono fun s hs => by rw [hH, if_neg hs]
      exact (((hφ.differentiableAt hto).div (hψ.differentiableAt hto) w032352).congr_of_eventuallyEq
        heq).differentiableWithinAt
  have w005232 : DifferentiableOn ℂ H (closedBall 0 ρ) := w830699.mono (closedBall_subset_ball w887066)
  have hc := w005232.circleIntegral_sub_inv_smul (mem_ball_self hρ)
  have w963259 : (∮ t in C(0, ρ), t⁻¹ • (φ t / ψ t)) = ∮ z in C(0, ρ), (z - 0)⁻¹ • H z := by
    refine circleIntegral.integral_congr hρ.le fun z hz => ?_
    simp only [sub_zero]
    rw [hH, if_neg (w825584 z hz)]
  rw [w963259, hc, smul_smul, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul, hH, if_neg w774950]

theorem w804920 {K : (Fin e → ℂ) → ℂ} {y : Fin e → ℂ} {r M : ℝ} (hr : 0 < r)
    (hK : DifferentiableOn ℂ K (ball y r)) (hM : ∀ z ∈ ball y r, ‖K z‖ ≤ M) :
    ‖fderiv ℂ K y‖ ≤ M / (r / 2) := by
  have w646646 : 0 ≤ M := (norm_nonneg _).trans (hM y (mem_ball_self hr))
  have w243701 : DifferentiableAt ℂ K y := hK.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have key : ∀ v : Fin e → ℂ, ‖v‖ ≤ 1 → ‖fderiv ℂ K y v‖ ≤ M / (r / 2) := by
    intro v w573381
    have w706694 : ∀ t : ℂ, ‖t‖ < r → y + t • v ∈ ball y r := fun t ht => by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      calc ‖t‖ * ‖v‖ ≤ ‖t‖ * 1 := by gcongr
        _ < r := by rw [mul_one]; exact ht
    have w572745 : DifferentiableOn ℂ (fun t : ℂ => K (y + t • v)) (ball 0 r) := by
      refine hK.comp ((differentiable_const _).add (differentiable_id.smul_const _)).differentiableOn ?_
      intro t ht
      exact w706694 t (by simpa using ht)
    have hderiv : deriv (fun t : ℂ => K (y + t • v)) 0 = fderiv ℂ K y v := by
      have h1 : HasDerivAt (fun t : ℂ => y + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0:ℂ)).smul_const v).const_add y
      have h2 : HasFDerivAt K (fderiv ℂ K y) (y + (0:ℂ) • v) := by simpa using w243701.hasFDerivAt
      exact (h2.comp_hasDerivAt (0:ℂ) h1).deriv
    have w367731 : (0:ℝ) < r / 2 := by positivity
    have w005232 : closure (ball (0:ℂ) (r / 2)) ⊆ ball 0 r := by
      rw [closure_ball (0:ℂ) w367731.ne']
      exact closedBall_subset_ball (by linarith)
    have hest := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := r / 2) w367731
      (w572745.mono w005232).diffContOnCl (fun z hz => hM _ (w706694 z (by rw [mem_sphere_zero_iff_norm.1 hz]; linarith)))
    rw [← hderiv]; exact hest
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rcases eq_or_ne v 0 with rfl | w573381
  · simp
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 w573381
    have w911673 : ‖((‖v‖ : ℂ))⁻¹ • v‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hn]
    have h4 := key _ w911673.le
    rw [map_smul, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, norm_norm] at h4
    rw [inv_mul_le_iff₀ (norm_pos_iff.2 w573381)] at h4
    linarith [h4]

end w472368

section w263371
variable {e : ℕ}

theorem w982947 {Ω : Set (Fin e → ℂ)} {f g : (Fin e → ℂ) → ℂ} (w976298 : IsOpen Ω)
    (hf : DifferentiableOn ℂ f Ω) (hg : DifferentiableOn ℂ g Ω)
    (w450980 : ∀ x ∈ Ω, ∃ᶠ y in 𝓝 x, g y ≠ 0) (hb : ∀ x ∈ Ω, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ C * ‖g y‖)
    (p : Fin e → ℂ) (hp : p ∈ Ω) :
    ∃ δ > 0, ∃ F : (Fin e → ℂ) → ℂ, ball p δ ⊆ Ω ∧ DifferentiableOn ℂ F (ball p δ) ∧
      ∀ x ∈ ball p δ, g x ≠ 0 → F x = f x / g x := by
  classical
  obtain ⟨r, hr, w364325⟩ := Metric.isOpen_iff.1 w976298 p hp
  obtain ⟨z, w101753, hz⟩ := ((w450980 p hp).and_eventually (ball_mem_nhds p hr)).exists
  obtain ⟨w, hw⟩ : ∃ w, w = z - p := ⟨_, rfl⟩
  have w351557 : Continuous fun t : ℂ => p + t • w := continuous_const.add (continuous_id.smul continuous_const)
  have w767005 : IsOpen {t : ℂ | p + t • w ∈ ball p r} := isOpen_ball.preimage w351557
  have w058356 : IsPreconnected {t : ℂ | p + t • w ∈ ball p r} := (w416667 (convex_ball p r) p w).isPreconnected
  have w997120 : (0:ℂ) ∈ {t : ℂ | p + t • w ∈ ball p r} := by simp [hr]
  have w314645 : (1:ℂ) ∈ {t : ℂ | p + t • w ∈ ball p r} := by simp [hw]; rw [← dist_eq_norm]; exact hz
  have hφ : DifferentiableOn ℂ (fun t : ℂ => g (p + t • w)) {t : ℂ | p + t • w ∈ ball p r} :=
    (hg.mono w364325).comp ((differentiable_const _).add (differentiable_id.smul_const _)).differentiableOn
      (fun t ht => ht)
  have hiso : ∀ᶠ t in 𝓝[≠] (0:ℂ), g (p + t • w) ≠ 0 := by
    rcases ((hφ.analyticOnNhd w767005) 0 w997120).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have := (hφ.analyticOnNhd w767005).eqOn_zero_of_preconnected_of_eventuallyEq_zero w058356 w997120 h w314645
      apply w101753
      simpa [hw] using this
    · exact h
  obtain ⟨ρ₀, w150613, w493954⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hiso)
  have hw1 : (‖w‖ + 1) ≠ 0 := by positivity
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, R₁ = r / (2 * (‖w‖ + 1)) := ⟨_, rfl⟩
  have w844396 : 0 < R₁ := by rw [hR₁]; positivity
  have hm : 0 < min ρ₀ R₁ := lt_min w150613 w844396
  obtain ⟨ρ, w782590⟩ : ∃ ρ : ℝ, ρ = min ρ₀ R₁ / 2 := ⟨_, rfl⟩
  have w083854 : 0 < ρ := by rw [w782590]; positivity
  have w510251 : ρ < ρ₀ := by have := min_le_left ρ₀ R₁; rw [w782590]; linarith
  have w887066 : ρ < R₁ := by have := min_le_right ρ₀ R₁; rw [w782590]; linarith
  have w706694 : ∀ x : Fin e → ℂ, ∀ t : ℂ, ‖x - p‖ < r / 2 → ‖t‖ < R₁ → x + t • w ∈ ball p r := by
    intro x t hx ht
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖t • w‖ ≤ r / 2 := by
      rw [norm_smul]
      calc ‖t‖ * ‖w‖ ≤ R₁ * (‖w‖ + 1) := by
            nlinarith [mul_le_mul_of_nonneg_right ht.le (norm_nonneg w), norm_nonneg t, norm_nonneg w]
        _ = r / 2 := by rw [hR₁, div_mul_eq_mul_div, mul_div_mul_right _ _ hw1]
    calc ‖x + t • w - p‖ = ‖(x - p) + t • w‖ := by congr 1; abel
      _ ≤ ‖x - p‖ + ‖t • w‖ := norm_add_le _ _
      _ < r := by linarith
  have w940304 : IsOpen (Ω ∩ g ⁻¹' {0}ᶜ) := hg.continuousOn.isOpen_inter_preimage w976298 isOpen_compl_singleton
  have hSc : IsCompact ((fun t : ℂ => p + t • w) '' sphere (0:ℂ) ρ) := (isCompact_sphere 0 ρ).image w351557
  have w341634 : (fun t : ℂ => p + t • w) '' sphere (0:ℂ) ρ ⊆ Ω ∩ g ⁻¹' {0}ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    have w147913 : ‖t‖ = ρ := mem_sphere_zero_iff_norm.1 ht
    refine ⟨w364325 (w706694 p t (by rw [sub_self, norm_zero]; positivity) (by rw [w147913]; exact w887066)), ?_⟩
    have w713276 : t ≠ 0 := by rintro rfl; rw [norm_zero] at w147913; linarith
    exact w493954 t (by rw [mem_ball_zero_iff, w147913]; exact w510251) w713276
  obtain ⟨ε, hε, w374749⟩ := hSc.exists_thickening_subset_open w940304 w341634
  have w506251 : cthickening (ε / 2) ((fun t : ℂ => p + t • w) '' sphere (0:ℂ) ρ) ⊆ Ω ∩ g ⁻¹' {0}ᶜ :=
    (cthickening_subset_thickening' hε (by linarith) _).trans w374749
  have w408446 : IsCompact (cthickening (ε / 2) ((fun t : ℂ => p + t • w) '' sphere (0:ℂ) ρ)) := hSc.cthickening
  obtain ⟨K, hK⟩ : ∃ K : (Fin e → ℂ) → ℂ, K = fun y => f y / g y := ⟨_, rfl⟩
  have w243701 : DifferentiableOn ℂ K (Ω ∩ g ⁻¹' {0}ᶜ) := fun y hy => by
    rw [hK]
    have h := ((hf y hy.1).mul ((hg y hy.1).inv hy.2)).mono (inter_subset_left (t := g ⁻¹' {0}ᶜ))
    simp only [div_eq_mul_inv]
    exact h
  obtain ⟨M, hM⟩ := w408446.exists_bound_of_continuousOn (w243701.continuousOn.mono w506251)
  have w752278 : ∀ x : Fin e → ℂ, ‖x - p‖ < ε / 4 → ∀ t ∈ sphere (0:ℂ) ρ,
      ball (x + t • w) (ε / 4) ⊆ cthickening (ε / 2) ((fun t : ℂ => p + t • w) '' sphere (0:ℂ) ρ) := by
    intro x hx t ht y hy
    refine Metric.mem_cthickening_of_dist_le y (p + t • w) (ε / 2) ((fun t : ℂ => p + t • w) '' sphere (0:ℂ) ρ) ⟨t, ht, rfl⟩ ?_
    have h1 : dist (x + t • w) (p + t • w) < ε / 4 := by
      rw [dist_eq_norm, add_sub_add_right_eq_sub]; exact hx
    have h2 : dist y (x + t • w) < ε / 4 := mem_ball.1 hy
    linarith [dist_triangle y (x + t • w) (p + t • w)]
  have w660186 : ∀ x : Fin e → ℂ, ‖x - p‖ < ε / 4 → ∀ t ∈ sphere (0:ℂ) ρ, x + t • w ∈ Ω ∩ g ⁻¹' {0}ᶜ :=
    fun x hx t ht => w506251 (w752278 x hx t ht (mem_ball_self (by positivity)))
  have hfd : ∀ x : Fin e → ℂ, ‖x - p‖ < ε / 4 → ∀ t ∈ sphere (0:ℂ) ρ,
      ‖fderiv ℂ K (x + t • w)‖ ≤ M / (ε / 4 / 2) := by
    intro x hx t ht
    refine w804920 (by positivity) ?_ ?_
    · exact w243701.mono ((w752278 x hx t ht).trans w506251)
    · exact fun z hz => hM z (w752278 x hx t ht hz)
  obtain ⟨F, hF⟩ : ∃ F : (Fin e → ℂ) → ℂ,
      F = fun x => ((2 * (Real.pi : ℂ) * I))⁻¹ • ∮ t in C(0, ρ), t⁻¹ • K (x + t • w) := ⟨_, rfl⟩
  have w672386 : ∀ θ : ℝ, circleMap 0 ρ θ ∈ sphere (0:ℂ) ρ := fun θ => circleMap_mem_sphere 0 w083854.le θ
  have w305907 : ∀ θ : ℝ, circleMap 0 ρ θ ≠ 0 := fun θ => circleMap_ne_center w083854.ne'
  have hdc : deriv (circleMap 0 ρ) = fun θ => circleMap 0 ρ θ * I := funext (deriv_circleMap 0 ρ)
  have w670569 : Continuous (deriv (circleMap 0 ρ)) := by
    rw [hdc]; exact (continuous_circleMap 0 ρ).mul continuous_const
  have w831171 : Continuous fun θ : ℝ => (circleMap 0 ρ θ)⁻¹ := (continuous_circleMap 0 ρ).inv₀ w305907
  have w568790 : ∀ x : Fin e → ℂ, ‖x - p‖ < ε / 4 →
      Continuous fun θ : ℝ => deriv (circleMap 0 ρ) θ • ((circleMap 0 ρ θ)⁻¹ • K (x + circleMap 0 ρ θ • w)) := by
    intro x hx
    have hKc : Continuous fun θ : ℝ => K (x + circleMap 0 ρ θ • w) :=
      w243701.continuousOn.comp_continuous (continuous_const.add ((continuous_circleMap 0 ρ).smul continuous_const))
        (fun θ => w660186 x hx _ (w672386 θ))
    exact w670569.smul (w831171.smul hKc)
  have w995398 : ∀ x₀ : Fin e → ℂ, ‖x₀ - p‖ < ε / 8 → DifferentiableAt ℂ F x₀ := by
    intro x₀ hx₀
    have hsub : ∀ x ∈ ball x₀ (ε / 8), ‖x - p‖ < ε / 4 := fun x hx => by
      have h1 : ‖x - x₀‖ < ε / 8 := by rw [← dist_eq_norm]; exact mem_ball.1 hx
      calc ‖x - p‖ = ‖(x - x₀) + (x₀ - p)‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖x₀ - p‖ := norm_add_le _ _
        _ < ε / 4 := by linarith
    have w235412 : ‖x₀ - p‖ < ε / 4 := by linarith
    have hderiv := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := MeasureTheory.volume)
      (a := 0) (b := 2 * Real.pi)
      (F := fun x θ => deriv (circleMap 0 ρ) θ • ((circleMap 0 ρ θ)⁻¹ • K (x + circleMap 0 ρ θ • w)))
      (F' := fun x θ => deriv (circleMap 0 ρ) θ • ((circleMap 0 ρ θ)⁻¹ • fderiv ℂ K (x + circleMap 0 ρ θ • w)))
      (x₀ := x₀) (bound := fun _ => ρ * (ρ⁻¹ * (M / (ε / 4 / 2))))
      (ball_mem_nhds x₀ (by positivity : (0:ℝ) < ε / 8))
      (Filter.eventually_of_mem (ball_mem_nhds x₀ (by positivity : (0:ℝ) < ε / 8)) fun x hx => (w568790 x (hsub x hx)).aestronglyMeasurable)
      ((w568790 x₀ w235412).intervalIntegrable 0 (2 * Real.pi))
      (by
        refine (w670569.aestronglyMeasurable).smul ((w831171.aestronglyMeasurable).smul ?_)
        exact ((measurable_fderiv ℂ K).comp (continuous_const.add
          ((continuous_circleMap 0 ρ).smul continuous_const)).measurable).aestronglyMeasurable)
      (MeasureTheory.ae_of_all _ fun θ _ x hx => by
        rw [norm_smul, norm_smul, hdc, norm_mul, norm_circleMap_zero, norm_inv, norm_circleMap_zero, norm_I,
          mul_one, abs_of_pos w083854]
        gcongr
        exact hfd x (hsub x hx) _ (w672386 θ))
      intervalIntegrable_const
      (MeasureTheory.ae_of_all _ fun θ _ x hx => by
        have hy := w660186 x (hsub x hx) _ (w672386 θ)
        have hK' : HasFDerivAt K (fderiv ℂ K (x + circleMap 0 ρ θ • w)) (x + circleMap 0 ρ θ • w) :=
          (w243701.differentiableAt (w940304.mem_nhds hy)).hasFDerivAt
        have w592256 : HasFDerivAt (fun x : Fin e → ℂ => x + circleMap 0 ρ θ • w)
            (ContinuousLinearMap.id ℂ (Fin e → ℂ)) x := (hasFDerivAt_id x).add_const _
        have h3 := ((hK'.comp x w592256).const_smul (circleMap 0 ρ θ)⁻¹).const_smul (deriv (circleMap 0 ρ) θ)
        rw [ContinuousLinearMap.comp_id] at h3
        exact h3)
    have h4 := hderiv.const_smul ((2 * (Real.pi : ℂ) * I))⁻¹
    rw [hF]
    exact h4.differentiableAt
  refine ⟨min (ε / 8) (r / 2), lt_min (by positivity) (by positivity), F, ?_, ?_, ?_⟩
  · exact (ball_subset_ball ((min_le_right _ _).trans (by linarith))).trans w364325
  · intro x hx
    have h1 : ‖x - p‖ < ε / 8 := by
      rw [← dist_eq_norm]; exact lt_of_lt_of_le (mem_ball.1 hx) (min_le_left _ _)
    exact (w995398 x h1).differentiableWithinAt
  · intro x hx hgx
    have w418287 : ‖x - p‖ < ε / 8 := by
      rw [← dist_eq_norm]; exact lt_of_lt_of_le (mem_ball.1 hx) (min_le_left _ _)
    have hx2 : ‖x - p‖ < r / 2 := by
      rw [← dist_eq_norm]; exact lt_of_lt_of_le (mem_ball.1 hx) (min_le_right _ _)
    have w501123 : ‖x - p‖ < ε / 4 := by linarith
    have hmaps : MapsTo (fun t : ℂ => x + t • w) (ball (0:ℂ) R₁) Ω := fun t ht =>
      w364325 (w706694 x t hx2 (by simpa using ht))
    have hcx : Continuous fun t : ℂ => x + t • w := continuous_const.add (continuous_id.smul continuous_const)
    have hdx : DifferentiableOn ℂ (fun t : ℂ => x + t • w) (ball (0:ℂ) R₁) :=
      ((differentiable_const _).add (differentiable_id.smul_const _)).differentiableOn
    have key := w629981 (φ := fun t => f (x + t • w)) (ψ := fun t => g (x + t • w)) w083854 w887066
      (hf.comp hdx hmaps) (hg.comp hdx hmaps) (by simpa using hgx)
      (fun t ht => (w660186 x w501123 t ht).2)
      (fun t ht => by
        obtain ⟨C, hC⟩ := hb _ (hmaps ht)
        exact ⟨C, (hcx.tendsto t).eventually hC⟩)
    rw [hF]
    simp only [hK]
    simpa using key

theorem w660433 : ∀ e (Ω : Set (Fin e → ℂ)) (f g : (Fin e → ℂ) → ℂ), IsOpen Ω → IsPreconnected Ω →
    DifferentiableOn ℂ f Ω → DifferentiableOn ℂ g Ω → (∃ x ∈ Ω, g x ≠ (0 : ℂ)) →
    (∀ x ∈ Ω, ∃ C : ℝ, ∀ᶠ y in nhds x, ‖f y‖ ≤ C * ‖g y‖) →
    ∃ q, DifferentiableOn ℂ q Ω ∧ ∀ x ∈ Ω, f x = q x * g x := by
  intro e Ω f g w976298 w214777 hf hg w713276 hb
  classical
  have w450980 := w589167 w976298 w214777 hg w713276
  obtain ⟨q, hq⟩ : ∃ q : (Fin e → ℂ) → ℂ, q = fun x => limUnder (𝓝[{y | g y ≠ 0}] x) (fun y => f y / g y) :=
    ⟨_, rfl⟩
  have hloc : ∀ p ∈ Ω, ∃ δ > 0, ∃ F : (Fin e → ℂ) → ℂ, ball p δ ⊆ Ω ∧ DifferentiableOn ℂ F (ball p δ) ∧
      (∀ x ∈ ball p δ, g x ≠ 0 → F x = f x / g x) ∧ ∀ x ∈ ball p δ, q x = F x := by
    intro p hp
    obtain ⟨δ, hδ, F, hsub, w995398, w839783⟩ := w982947 w976298 hf hg w450980 hb p hp
    refine ⟨δ, hδ, F, hsub, w995398, w839783, fun x hx => ?_⟩
    have w535796 := hsub hx
    haveI : (𝓝[{y | g y ≠ 0}] x).NeBot := frequently_iff_neBot.1 (w450980 x w535796)
    have hFc : ContinuousAt F x := (w995398.differentiableAt (isOpen_ball.mem_nhds hx)).continuousAt
    have ht : Tendsto (fun y => f y / g y) (𝓝[{y | g y ≠ 0}] x) (𝓝 (F x)) := by
      refine (hFc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      have h1 : ∀ᶠ y in 𝓝[{y | g y ≠ 0}] x, y ∈ ball p δ := nhdsWithin_le_nhds (isOpen_ball.mem_nhds hx)
      filter_upwards [h1, self_mem_nhdsWithin] with y hy hgy
      exact w839783 y hy hgy
    rw [hq]
    exact ht.limUnder_eq
  refine ⟨q, fun p hp => ?_, fun x hx => ?_⟩
  · obtain ⟨δ, hδ, F, hsub, w995398, w839783, w674725⟩ := hloc p hp
    have heq : q =ᶠ[𝓝 p] F := Filter.eventually_of_mem (ball_mem_nhds p hδ) w674725
    exact ((w995398.differentiableAt (ball_mem_nhds p hδ)).congr_of_eventuallyEq heq).differentiableWithinAt
  · by_cases hgx : g x = 0
    · obtain ⟨C, hC⟩ := hb x hx
      have h1 := hC.self_of_nhds
      rw [hgx, norm_zero, mul_zero] at h1
      rw [hgx, mul_zero]
      exact norm_le_zero_iff.1 h1
    · obtain ⟨δ, hδ, F, hsub, w995398, w839783, w674725⟩ := hloc x hx
      rw [w674725 x (mem_ball_self hδ), w839783 x (mem_ball_self hδ) hgx, div_mul_cancel₀ _ hgx]

end w263371

theorem w307196 : w624149 := w660433

end w581521.w569026
