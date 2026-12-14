import P.M50454

noncomputable section

namespace w439130.w705092.v028199

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open w772194 (v506607 w142498)

namespace w651972

variable {n : ℕ}

def v957874 (a ξ : v506607 (n + 1)) : ℂ := ξ 0 - (a 0 + ∑ i : Fin n, a i.succ * ξ i.succ)

def v994369 : v506607 (n + 1) := Pi.single 0 1

lemma w411955 (a ξ : v506607 (n + 1)) (t : ℂ) : v957874 a (ξ + t • v994369) = v957874 a ξ + t := by
  simp [v957874, v994369, Fin.succ_ne_zero]
  ring

lemma w820821 (t : ℂ) : ‖t • (v994369 : v506607 (n + 1))‖ = ‖t‖ := by
  rw [norm_smul, v994369, Pi.norm_single, norm_one, mul_one]

lemma w705802 (a : v506607 (n + 1)) : Differentiable ℂ (v957874 a) := by
  unfold v957874
  fun_prop

lemma w432284 (a : v506607 (n + 1)) : Continuous (v957874 a) := (w705802 a).continuous

lemma v144617 (a : v506607 (n + 1)) {O : Set (v506607 (n + 1))} (hO : IsOpen O) {ξ : v506607 (n + 1)}
    (hξ : ξ ∈ O) : ξ ∈ closure {η ∈ O | v957874 a η ≠ 0} := by
  have ht : Tendsto (fun t : ℂ => ξ + t • (v994369 : v506607 (n + 1))) (𝓝[≠] 0) (𝓝 ξ) := by
    have hc : Continuous (fun t : ℂ => ξ + t • (v994369 : v506607 (n + 1))) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ξ + t • v994369 ∈ O := ht.eventually (hO.mem_nhds hξ)
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ -v957874 a ξ := by
    by_cases h : v957874 a ξ = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [h] using ht
    · exact (eventually_ne_nhds (by intro h'; apply h; linear_combination h')).filter_mono
        nhdsWithin_le_nhds
  filter_upwards [h1, h2] with t h1 h2
  refine ⟨h1, ?_⟩
  rw [w411955]
  intro h
  exact h2 (by linear_combination h)

lemma w514356 (a : v506607 (n + 1)) {O : Set (v506607 (n + 1))} (hO : IsOpen O)
    {G : v506607 (n + 1) → ℂ} (hG : ContinuousOn G O) (h0 : ∀ η ∈ O, v957874 a η ≠ 0 → G η = 0)
    {ξ : v506607 (n + 1)} (hξ : ξ ∈ O) : G ξ = 0 := by
  have hc : ContinuousWithinAt G {η ∈ O | v957874 a η ≠ 0} ξ := (hG ξ hξ).mono (sep_subset _ _)
  have hm := hc.mem_closure_image (v144617 a hO hξ)
  have hsub : G '' {η ∈ O | v957874 a η ≠ 0} ⊆ {0} := by
    rintro _ ⟨η, ⟨h1, h2⟩, rfl⟩
    exact h0 η h1 h2
  simpa using closure_mono hsub hm

lemma w662859 (a : v506607 (n + 1)) {ξ : v506607 (n + 1)} (hl : v957874 a ξ = 0) {ρ : ℝ}
    (hρ : 0 < ρ) : ∀ᶠ z in 𝓝 ξ, ‖v957874 a z‖ < ρ / 4 ∧ dist z ξ < ρ / 4 := by
  have ht := (w432284 a).tendsto ξ
  rw [hl] at ht
  have h1 : ∀ᶠ z in 𝓝 ξ, ‖v957874 a z‖ < ρ / 4 := by
    have := ht.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  exact h1.and (Metric.ball_mem_nhds ξ (by positivity))

lemma w138903 (a z ξ : v506607 (n + 1)) {ρ : ℝ} (w475613 : ‖v957874 a z‖ < ρ / 4) (w441784 : dist z ξ < ρ / 4)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) (ρ / 2)) : z + (t - v957874 a z) • v994369 ∈ ball ξ ρ := by
  rw [mem_ball, dist_eq_norm] at *
  rw [sub_zero] at ht
  calc ‖z + (t - v957874 a z) • v994369 - ξ‖ = ‖(z - ξ) + (t - v957874 a z) • v994369‖ := by congr 1; abel
    _ ≤ ‖z - ξ‖ + ‖t - v957874 a z‖ := by rw [← w820821 (n := n)]; exact norm_add_le          _ _
    _ ≤ ‖z - ξ‖ + (‖t‖ + ‖v957874 a z‖) := by gcongr; exact norm_sub_le _ _
    _ < ρ / 4 + (ρ / 2 + ρ / 4) := by gcongr
    _ = ρ := by ring

lemma w645098 (a z : v506607 (n + 1)) (t : ℂ) : v957874 a (z + (t - v957874 a z) • v994369) = t := by
  rw [w411955]; ring

lemma w598772 (a z : v506607 (n + 1)) :
    Differentiable ℂ (fun t : ℂ => z + (t - v957874 a z) • (v994369 : v506607 (n + 1))) := by
  fun_prop

lemma w157998 (a : v506607 (n + 1)) {O : Set (v506607 (n + 1))} (hO : IsOpen O)
    {h : v506607 (n + 1) → ℂ} (hd : DifferentiableOn ℂ h O) (hz : ∀ η ∈ O, v957874 a η = 0 → h η = 0)
    {ξ : v506607 (n + 1)} (hξ : ξ ∈ O) :
    ∃ r > 0, ∃ M : ℝ, ∀ z ∈ ball ξ r ∩ {η ∈ O | v957874 a η ≠ 0}, ‖h z / v957874 a z‖ ≤ M := by
  have hc : ContinuousAt h ξ := hd.continuousOn.continuousAt (hO.mem_nhds hξ)
  by_cases hl : v957874 a ξ = 0
  · obtain ⟨R, hR, w298347⟩ := Metric.isOpen_iff.mp hO ξ hξ
    obtain ⟨R', hR', w574968⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
    set ρ := min R R' with w782590
    have hρ : 0 < ρ := lt_min hR hR'
    have hball : ∀ w ∈ ball ξ ρ, w ∈ O ∧ ‖h w‖ ≤ 1 := by
      intro w hw
      refine ⟨w298347 (ball_subset_ball (min_le_left _ _) hw), ?_⟩
      have := w574968 (lt_of_lt_of_le (mem_ball.mp hw) (min_le_right _ _))
      rw [dist_eq_norm, hz ξ hξ hl, sub_zero] at this
      exact this.le
    obtain ⟨r, hr, w877478⟩ := Metric.eventually_nhds_iff_ball.mp (w662859 a hl hρ)
    refine ⟨r, hr, 1 / (ρ / 2), fun z hz' => ?_⟩
    obtain ⟨w475613, w441784⟩ := w877478 z hz'.1
    set φ : ℂ → ℂ := fun t => h (z + (t - v957874 a z) • v994369) with hφ
    have hmem := fun t (ht : t ∈ ball (0 : ℂ) (ρ / 2)) => w138903 a z ξ w475613 w441784 ht
    have w366310 : DifferentiableOn ℂ φ (ball 0 (ρ / 2)) :=
      (hd.mono (fun w hw => (hball w hw).1)).comp (w598772 a z).differentiableOn hmem
    have w018247 : φ 0 = 0 := by
      apply hz _ (hball _ (hmem 0 (mem_ball_self (by positivity)))).1
      exact w645098 a z 0
    have hmaps : MapsTo φ (ball 0 (ρ / 2)) (closedBall (φ 0) 1) := by
      intro t ht
      rw [mem_closedBall, w018247, dist_zero_right]
      exact (hball _ (hmem t ht)).2
    have w660186 : v957874 a z ∈ ball (0 : ℂ) (ρ / 2) := by
      rw [mem_ball, dist_zero_right]; linarith
    have key := Complex.norm_dslope_le_div_of_mapsTo_ball w366310 hmaps w660186
    rw [dslope_of_ne _ hz'.2.2, slope_def_module, w018247, sub_zero, sub_zero] at key
    have w836293 : φ (v957874 a z) = h z := by simp [hφ]
    rw [w836293, smul_eq_mul, inv_mul_eq_div] at key
    exact key
  · have hq : ContinuousAt (fun η => h η / v957874 a η) ξ := hc.div (w432284 a).continuousAt hl
    have w000881 : ∀ᶠ z in 𝓝 ξ, ‖h z / v957874 a z‖ < ‖h ξ / v957874 a ξ‖ + 1 :=
      hq.norm.eventually (gt_mem_nhds (by linarith))
    obtain ⟨r, hr, w877478⟩ := Metric.eventually_nhds_iff_ball.mp w000881
    exact ⟨r, hr, _, fun z hz' => (w877478 z hz'.1).le⟩

lemma w627650 (w035530 : w879523) (a : v506607 (n + 1)) {O : Set (v506607 (n + 1))} (hO : IsOpen O)
    {h : v506607 (n + 1) → ℂ} (hd : DifferentiableOn ℂ h O) (hz : ∀ η ∈ O, v957874 a η = 0 → h η = 0) :
    ∃ G, DifferentiableOn ℂ G O ∧ ∀ η ∈ O, h η = v957874 a η * G η := by
  have w877104 : DifferentiableOn ℂ (fun η => h η / v957874 a η) {η ∈ O | v957874 a η ≠ 0} := by
    have : DifferentiableOn ℂ (fun η => h η * (v957874 a η)⁻¹) {η ∈ O | v957874 a η ≠ 0} :=
      (hd.mono (sep_subset _ _)).mul
        ((w705802 a).differentiableOn.inv (fun η hη => hη.2))
    simpa only [div_eq_mul_inv] using this
  obtain ⟨G, hG, w415612⟩ := w035530 (n + 1) O (v957874 a) (fun η => h η / v957874 a η) hO
    (w705802 a).differentiableOn (fun ξ hξ => v144617 a hO hξ) w877104 (by
      intro ξ hξ
      obtain ⟨r, hr, M, hM⟩ := w157998 a hO hd hz hξ
      refine ⟨r, hr, ?_⟩
      calc ∫⁻ z in ball ξ r ∩ {η ∈ O | v957874 a η ≠ 0}, ‖h z / v957874 a z‖ₑ ^ 2
          ≤ ∫⁻ _ in ball ξ r ∩ {η ∈ O | v957874 a η ≠ 0}, ENNReal.ofReal M ^ 2 := by
            apply setLIntegral_mono measurable_const
            intro z hz'
            gcongr
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hM z hz')
        _ < ⊤ := by
            rw [setLIntegral_const]
            exact ENNReal.mul_lt_top (by simp)
              (lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top))
  refine ⟨G, hG, fun η hη => ?_⟩
  have := w514356 a hO (G := fun η => h η - v957874 a η * G η)
    (hd.continuousOn.sub ((w432284 a).continuousOn.mul hG.continuousOn))
    (fun η hη hl => by
      show h η - v957874 a η * G η = 0
      rw [w415612 ⟨hη, hl⟩]
      field_simp
      ring) hη
  exact sub_eq_zero.mp this

lemma w381663 (a : v506607 (n + 1)) {O : Set (v506607 (n + 1))} (hO : IsOpen O)
    {h : v506607 (n + 1) → ℂ}
    (w157548 : ∀ u : ℕ, ∃ G, DifferentiableOn ℂ G O ∧ ∀ η ∈ O, h η = v957874 a η ^ u * G η)
    {ξ : v506607 (n + 1)} (hξ : ξ ∈ O) (hl : v957874 a ξ = 0) : ∀ᶠ η in 𝓝 ξ, h η = 0 := by
  obtain ⟨R, hR, w298347⟩ := Metric.isOpen_iff.mp hO ξ hξ
  have hd : DifferentiableOn ℂ h O := by
    obtain ⟨G, hG, w415612⟩ := w157548 0
    exact hG.congr (fun η hη => by simpa using w415612 η hη)
  filter_upwards [w662859 a hl hR] with z ⟨w475613, w441784⟩
  set φ : ℂ → ℂ := fun t => h (z + (t - v957874 a z) • v994369) with hφ
  have hmem := fun t (ht : t ∈ ball (0 : ℂ) (R / 2)) => w298347 (w138903 a z ξ w475613 w441784 ht)
  have hφa : AnalyticOnNhd ℂ φ (ball 0 (R / 2)) :=
    (hd.comp (w598772 a z).differentiableOn hmem).analyticOnNhd isOpen_ball
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (R / 2) := mem_ball_self (by positivity)
  have htop : analyticOrderAt φ 0 = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.mpr (fun u => ?_)
    rw [natCast_le_analyticOrderAt (hφa 0 h0)]
    obtain ⟨G, hG, w415612⟩ := w157548 u
    refine ⟨fun t => G (z + (t - v957874 a z) • v994369),
      (hG.comp (w598772 a z).differentiableOn hmem).analyticOnNhd isOpen_ball 0 h0, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    simp only [hφ, sub_zero, smul_eq_mul]
    rw [w415612 _ (hmem t ht), w645098]
  rw [analyticOrderAt_eq_top] at htop
  have w579418 := hφa.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) (R / 2)).isPreconnected h0 htop
  have w660186 : v957874 a z ∈ ball (0 : ℂ) (R / 2) := by
    rw [mem_ball, dist_zero_right]; linarith
  have := w579418 w660186
  simpa [hφ] using this

lemma w363425 {m : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    (F : Fin (n + 1) → MvPolynomial (Fin m) ℂ)
    (η : v506607 m) : MvPolynomial.eval η (MvPolynomial.aeval F P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval η (F i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

lemma v950857 {X : Type} (U : w166840 X (n + 1)) (a : v506607 (n + 1))
    (w721173 : (U.slice a).Δ ≠ 0) : ∃ ξ : v506607 (n + 1), v957874 a ξ = 0 ∧ MvPolynomial.eval ξ U.Δ ≠ 0 := by
  obtain ⟨η, hη⟩ : ∃ η : v506607 n, MvPolynomial.eval η (U.slice a).Δ ≠ 0 := by
    by_contra w264725
    push Not at w264725
    exact w721173 (MvPolynomial.funext (fun η => by simpa using w264725 η))
  refine ⟨Fin.cons (a 0 + ∑ i : Fin n, a i.succ * η i) η, by simp [v957874], ?_⟩
  convert hη using 1
  simp only [w166840.slice]
  rw [w363425]
  congr 2
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

end w651972

theorem w651972 : w243556 := by
  intro l n X _ U a f hU hf
  obtain ⟨hpc, hcard, -, hloc, w938110, -, -, hcomp⟩ := l.w793227 (n + 1) X U hU
  have w365541 : ∀ x, U.v489398 a x = w651972.v957874 a (U.p x) := fun x => rfl
  have w800729 : ∀ x ∈ U.Ω, ∃ O σ, U.w166675 O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x := by
    intro x hx
    obtain ⟨O, σ, hs, h1, h2, -⟩ := (w938110 f).1 hf x hx
    exact ⟨O, σ, hs, h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hz x hx
    obtain ⟨O, σ, hs, h1, h2⟩ := w800729 x hx
    have := w651972.w514356 a hs.1 (G := f ∘ σ) (hf O σ hs).continuousOn
      (fun η hη hl => by
        have h3 := hz (σ η) (hs.2.2 η hη).1
        rw [w365541, (hs.2.2 η hη).2] at h3
        exact (mul_eq_zero.mp h3).resolve_left hl) h1
    simpa [h2] using this
  · intro w721173
    have w503237 : ∀ O σ, U.w166675 O σ →
        ∃ G, DifferentiableOn ℂ G O ∧ ∀ η ∈ O, f (σ η) = w651972.v957874 a η * G η := by
      intro O σ hs
      refine w651972.w627650 l.w338512 a hs.1 (hf O σ hs) (fun η hη hl => ?_)
      refine w721173 _ ⟨(hs.2.2 η hη).1, ?_⟩
      rw [(hs.2.2 η hη).2]
      exact sub_eq_zero.mp hl
    set S' : Set X := {y | y ∈ U.Ω ∧ U.v489398 a y ≠ 0} with hS'
    have w799368 : S' ⊆ U.Ω := fun y hy => hy.1
    let g : X → ℂ := fun x => limUnder (𝓝[S'] x) (fun y => f y / U.v489398 a y)
    have hg : ∀ O σ, U.w166675 O σ → ∀ G, DifferentiableOn ℂ G O →
        (∀ η ∈ O, f (σ η) = w651972.v957874 a η * G η) → ∀ ξ ∈ O, g (σ ξ) = G ξ := by
      intro O σ hs G hG w415612 ξ hξ
      have hx := hs.2.2 ξ hξ
      have : (𝓝[S'] (σ ξ)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot]
        have w005232 := w651972.v144617 a hs.1 hξ
        have hc : ContinuousWithinAt σ {η ∈ O | w651972.v957874 a η ≠ 0} ξ :=
          (hs.2.1 ξ hξ).mono (sep_subset _ _)
        refine closure_mono ?_ (hc.mem_closure_image w005232)
        rintro _ ⟨η, ⟨h1, h2⟩, rfl⟩
        exact ⟨(hs.2.2 η h1).1, by rw [w365541, (hs.2.2 η h1).2]; exact h2⟩
      apply Filter.Tendsto.limUnder_eq
      have w167635 : Tendsto U.p (𝓝[U.Ω] (σ ξ)) (𝓝 ξ) := by
        have := hpc (σ ξ) hx.1
        rw [ContinuousWithinAt, hx.2] at this
        exact this
      have w112793 : Tendsto (G ∘ U.p) (𝓝[U.Ω] (σ ξ)) (𝓝 (G ξ)) :=
        ((hG.continuousOn.continuousAt (hs.1.mem_nhds hξ)).tendsto).comp w167635
      refine (w112793.mono_left (nhdsWithin_mono _ w799368)).congr' ?_
      have h1 : ∀ᶠ y in 𝓝[U.Ω] (σ ξ), σ (U.p y) = y := hloc O σ hs ξ hξ
      have h2 : ∀ᶠ y in 𝓝[U.Ω] (σ ξ), U.p y ∈ O := w167635 (hs.1.mem_nhds hξ)
      filter_upwards [nhdsWithin_mono _ w799368 h1, nhdsWithin_mono _ w799368 h2, self_mem_nhdsWithin]
        with y hy1 hy2 w722886
      have e := w415612 _ hy2
      rw [hy1] at e
      have w713276 : U.v489398 a y ≠ 0 := w722886.2
      rw [Function.comp_apply, eq_div_iff w713276, e, w365541]
      ring
    refine ⟨g, fun O σ hs => ?_, fun x hx => ?_⟩
    · obtain ⟨G, hG, w415612⟩ := w503237 O σ hs
      exact hG.congr (fun ξ hξ => hg O σ hs G hG w415612 ξ hξ)
    · obtain ⟨O, σ, hs, h1, h2⟩ := w800729 x hx
      obtain ⟨G, hG, w415612⟩ := w503237 O σ hs
      have e1 := w415612 _ h1
      have e2 := hg O σ hs G hG w415612 _ h1
      rw [h2] at e1 e2
      rw [e1, e2, w365541]
  · intro w721173 w157548 x0 hx0
    by_contra w713276
    set V : w166840 X (n + 1) := ⟨connectedComponentIn U.Ω x0, U.p, U.Δ⟩ with w885043
    have hV : V.w712291 := hcomp x0 hx0
    obtain ⟨-, w846230, -, -, -, -, w629920, -⟩ := l.w793227 (n + 1) X V hV.1
    have w069016 : V.Ω ⊆ U.Ω := connectedComponentIn_subset _ _
    have w343510 : x0 ∈ V.Ω := mem_connectedComponentIn hx0
    obtain ⟨ξ, w366015, w286080⟩ := w651972.v950857 U a w721173
    have w795580 : V.v957260 ≠ 0 := by
      rw [← w846230 (U.p x0) (hU.2.1 x0 hx0)]
      exact ((Set.ncard_pos (hV.1.2.2.2 _)).mpr ⟨x0, w343510, Set.mem_singleton _⟩).ne'
    obtain ⟨y, hyV, hyp⟩ : (V.v288850 ξ).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [w846230 ξ w286080]; exact w795580)
    have hyp' : U.p y = ξ := hyp
    obtain ⟨O, σ, hs, h1, h2⟩ := w800729 y (w069016 hyV)
    rw [hyp'] at h1 h2
    have w526433 : ∀ u : ℕ, ∃ G, DifferentiableOn ℂ G O ∧
        ∀ η ∈ O, (f ∘ σ) η = w651972.v957874 a η ^ u * G η := by
      intro u
      obtain ⟨g, hg, w112245⟩ := w157548 u
      refine ⟨g ∘ σ, hg O σ hs, fun η hη => ?_⟩
      have := w112245 _ (hs.2.2 η hη).1
      rw [w365541, (hs.2.2 η hη).2] at this
      exact this
    have w579418 := w651972.w381663 a hs.1 w526433 h1 w366015
    obtain ⟨r, hr, w877478⟩ := Metric.eventually_nhds_iff_ball.mp (w579418.and (hs.1.mem_nhds h1))
    have w194465 : σ '' ball ξ r ⊆ V.Ω := by
      have hpre : IsPreconnected (σ '' ball ξ r) :=
        (convex_ball ξ r).isPreconnected.image σ (hs.2.1.mono (fun η hη => (w877478 η hη).2))
      have w200469 : σ '' ball ξ r ⊆ U.Ω := by
        rintro _ ⟨η, hη, rfl⟩
        exact (hs.2.2 η (w877478 η hη).2).1
      have := hpre.subset_connectedComponentIn ⟨ξ, mem_ball_self hr, h2⟩ w200469
      rwa [← connectedComponentIn_eq hyV] at this
    have hvol : 0 < volume (V.p '' {x ∈ V.Ω | f x = 0}) := by
      refine lt_of_lt_of_le (Metric.measure_ball_pos volume ξ hr) (measure_mono ?_)
      intro η hη
      exact ⟨σ η, ⟨w194465 ⟨η, hη, rfl⟩, (w877478 η hη).1⟩, (hs.2.2 η (w877478 η hη).2).2⟩
    have w593240 : V.w750543 f := fun O' σ' hs' => hf O' σ'
      ⟨hs'.1, hs'.2.1, fun η hη => ⟨w069016 (hs'.2.2 η hη).1, (hs'.2.2 η hη).2⟩⟩
    exact hvol.ne' (w629920 isPreconnected_connectedComponentIn f w593240 ⟨x0, w343510, w713276⟩).2

end w439130.w705092.v028199
