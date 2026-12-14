import P.M51216

noncomputable section

open Set Filter Topology Metric Complex

namespace w439130.w705092.w057328
open w772194 (v506607)
open v746865

variable {n : ℕ}

private def w500574 (S : Fin n → Prop) [DecidablePred S] (w : v506607 n) : v506607 n :=
  fun i => if S i then exp (w i) else w i

private def w035992 (S : Fin n → Prop) [DecidablePred S] (k : Fin n → ℕ) (w : v506607 n) : v506607 n :=
  fun i => if S i then w i + 2 * Real.pi * I * k i else w i

private lemma w884098 (S : Fin n → Prop) [DecidablePred S] (k : Fin n → ℕ) (w : v506607 n) :
    w500574 S (w035992 S k w) = w500574 S w := by
  funext i
  by_cases h : S i
  · simp only [w500574, w035992, h, ↓reduceIte]
    rw [Complex.exp_add, show 2 * (Real.pi : ℂ) * I * (k i : ℂ) = (k i : ℂ) * (2 * Real.pi * I) by ring,
      Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  · simp [w500574, w035992, h]

private lemma w022739 (S : Fin n → Prop) [DecidablePred S] (k : Fin n → ℕ) :
    Continuous (w035992 S k) := by
  refine continuous_pi fun i => ?_
  by_cases h : S i
  · simp only [w035992, h, ↓reduceIte]; fun_prop
  · simp only [w035992, h, ↓reduceIte]; fun_prop

private lemma w624626 (S : Fin n → Prop) [DecidablePred S] (w v : v506607 n) :
    AnalyticAt ℂ (fun s : ℂ => w500574 S (w + s • v)) 0 := by
  refine analyticAt_pi_iff.mpr fun i => ?_
  by_cases h : S i
  · simp only [w500574, h, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  · simp only [w500574, h, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop

private lemma w912567 (S : Fin n → Prop) [DecidablePred S] :
    AnalyticOnNhd ℂ (w500574 S) univ := by
  intro x _
  refine analyticAt_pi_iff.mpr fun i => ?_
  have hp : AnalyticAt ℂ (fun w : v506607 n => w i) x := (ContinuousLinearMap.proj (R := ℂ) i).analyticAt x
  by_cases h : S i
  · simp only [w500574, h, ↓reduceIte]
    exact analyticAt_cexp.comp hp
  · simp only [w500574, h, ↓reduceIte]
    exact hp

private lemma w227855 (S : Fin n → Prop) [DecidablePred S] (w183258 : v506607 n) (ρ : ℝ)
    (h : ∀ i, S i → w183258 i = 0) : Convex ℝ (w500574 S ⁻¹' ball w183258 ρ) := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [ball_eq_empty.mpr hρ, preimage_empty]; exact convex_empty
  intro x hx y hy a b ha hb hab
  simp only [mem_preimage, mem_ball, dist_pi_lt_iff hρ] at hx hy ⊢
  intro i
  have hxi := hx i
  have hyi := hy i
  by_cases hS : S i
  · simp only [w500574, hS, ↓reduceIte, h i hS, dist_zero_right, Complex.norm_exp, Pi.add_apply, Pi.smul_apply,
      Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul] at hxi hyi ⊢
    rw [← Real.lt_log_iff_exp_lt hρ] at hxi hyi ⊢
    calc a * (x i).re + b * (y i).re < a * Real.log ρ + b * Real.log ρ := by
          rcases ha.lt_or_eq with ha' | ha'
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxi ha')
              (mul_le_mul_of_nonneg_left hyi.le hb)
          · subst ha'
            have hb' : b = 1 := by linarith
            subst hb'; simpa using hyi
      _ = Real.log ρ := by rw [← add_mul, hab, one_mul]
  · simp only [w500574, hS, ↓reduceIte, Pi.add_apply, Pi.smul_apply, dist_eq_norm] at hxi hyi ⊢
    have : a • x i + b • y i - w183258 i = a • (x i - w183258 i) + b • (y i - w183258 i) := by
      conv_lhs => rw [show w183258 i = a • w183258 i + b • w183258 i by rw [← add_smul, hab, one_smul]]
      rw [smul_sub, smul_sub]; abel
    rw [this]
    calc ‖a • (x i - w183258 i) + b • (y i - w183258 i)‖ ≤ a * ‖x i - w183258 i‖ + b * ‖y i - w183258 i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < ρ := by
          rcases ha.lt_or_eq with ha' | ha'
          · nlinarith [mul_lt_mul_of_pos_left hxi ha', mul_le_mul_of_nonneg_left hyi.le hb]
          · subst ha'
            have hb' : b = 1 := by linarith
            subst hb'; simpa using hyi

private lemma w330848 {X Z G A : Type} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace A] [Group G]
    [MulAction G Z] {π : Z → X} (hπ : Order.v431334 G π univ) {s : Set A} (hs : IsPreconnected s) {f g : A → Z}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hfg : ∀ a ∈ s, π (f a) = π (g a)) {a₀ : A} (ha₀ : a₀ ∈ s)
    (he : f a₀ = g a₀) : EqOn f g s := by
  have hcov : IsCoveringMap π := fun x => hπ.covering x (mem_univ x)
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  have := hcov.eq_of_comp_eq (g₁ := s.domRestrict f) (g₂ := s.domRestrict g) hf.domRestrict hg.domRestrict
    (funext fun a => hfg a a.2) ⟨a₀, ha₀⟩ he
  intro a ha
  exact congrFun this ⟨a, ha⟩

private lemma w871312 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s ≠ 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), f s = s ^ analyticOrderNatAt f 0 * u s := by
  have htop : analyticOrderAt f 0 ≠ ⊤ := by
    intro ht
    rw [analyticOrderAt_eq_top] at ht
    have := (h.and (nhdsWithin_le_nhds ht)).exists
    obtain ⟨s, hs, hs'⟩ := this
    exact hs hs'
  obtain ⟨u, hu, hu0, hfu⟩ := (hf.analyticOrderAt_eq_natCast).1 (Nat.cast_analyticOrderNatAt htop).symm
  exact ⟨u, hu, hu0, hfu.mono fun s hs => by simpa [smul_eq_mul] using hs⟩

private lemma w442463 (S : Fin n → Prop) [DecidablePred S] (ζ : ℂ → v506607 n) (hζ : AnalyticAt ℂ ζ 0)
    (hS : ∀ i, S i → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ s i ≠ 0) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ w : ℝ → v506607 n, Continuous w ∧
      (∀ θ, w500574 S (w θ) = ζ (circleMap 0 r θ)) ∧
        w (2 * Real.pi) = w035992 S (fun i => analyticOrderNatAt (fun s => ζ s i) 0) (w 0) := by
  set k : Fin n → ℕ := fun i => analyticOrderNatAt (fun s => ζ s i) 0 with hk
  have w694545 : ∀ i, AnalyticAt ℂ (fun s => ζ s i) 0 := analyticAt_pi_iff.1 hζ
  have hex : ∀ i, ∃ u : ℂ → ℂ, S i → AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), ζ s i = s ^ k i * u s := by
    intro i
    by_cases hi : S i
    · obtain ⟨u, h1, h2, h3⟩ := w871312 (w694545 i) (hS i hi)
      exact ⟨u, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨fun _ => 1, fun h => absurd h hi⟩
  choose u hu using hex
  have w752278 : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt ζ s ∧ ∀ i, S i →
      (ζ s i = s ^ k i * u i s ∧ ContinuousAt (u i) s ∧ u i s / u i 0 ∈ slitPlane) := by
    refine (hζ.eventually_analyticAt.mono fun s hs => hs.continuousAt).and ?_
    rw [eventually_all]
    intro i
    by_cases hi : S i
    · obtain ⟨h1, h2, h3⟩ := hu i hi
      have w295790 : ∀ᶠ s in 𝓝 (0 : ℂ), u i s / u i 0 ∈ slitPlane := by
        have ht : Tendsto (fun s => u i s / u i 0) (𝓝 0) (𝓝 (u i 0 / u i 0)) :=
          h1.continuousAt.tendsto.div_const _
        rw [div_self h2] at ht
        exact ht (isOpen_slitPlane.mem_nhds one_mem_slitPlane)
      filter_upwards [h3, h1.eventually_analyticAt, w295790] with s hs1 w344415 w874173 _
      exact ⟨hs1, w344415.continuousAt, w874173⟩
    · exact Eventually.of_forall fun s h => absurd h hi
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff.1 w752278
  filter_upwards [Ioo_mem_nhdsGT hr₁] with r hr
  have hmem : ∀ θ : ℝ, dist (circleMap 0 r θ) 0 < r₁ := by
    intro θ
    rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
    exact hr.2
  have w167635 := fun θ => hball (hmem θ)
  refine ⟨fun θ i => if S i then (k i : ℂ) * ((Real.log r : ℂ) + θ * I) +
      (log (u i 0) + log (u i (circleMap 0 r θ) / u i 0)) else ζ (circleMap 0 r θ) i, ?_, ?_, ?_⟩
  · refine continuous_pi fun i => ?_
    by_cases hi : S i
    · simp only [hi, ↓reduceIte]
      refine continuous_iff_continuousAt.2 fun θ => ?_
      refine (show Continuous fun θ : ℝ => (k i : ℂ) * ((Real.log r : ℂ) + θ * I) by fun_prop).continuousAt.add ?_
      refine continuousAt_const.add (ContinuousAt.clog ?_ ((w167635 θ).2 i hi).2.2)
      exact (((w167635 θ).2 i hi).2.1.comp (continuous_circleMap 0 r).continuousAt).div_const _
    · simp only [hi, ↓reduceIte]
      refine continuous_iff_continuousAt.2 fun θ => ?_
      exact (continuous_apply i).continuousAt.comp ((w167635 θ).1.comp (continuous_circleMap 0 r).continuousAt)
  · intro θ
    funext i
    simp only [w500574]
    by_cases hi : S i
    · simp only [hi, ↓reduceIte]
      obtain ⟨h1, -, h3⟩ := (w167635 θ).2 i hi
      have hu0 : u i 0 ≠ 0 := (hu i hi).2.1
      rw [h1, exp_add, exp_add, exp_log hu0, exp_log (slitPlane_ne_zero h3), exp_nat_mul, exp_add,
        ← ofReal_exp, Real.exp_log hr.1, circleMap, zero_add]
      field_simp
    · simp [hi]
  · funext i
    simp only [w035992]
    have hper : circleMap 0 r (2 * Real.pi) = circleMap 0 r 0 := by
      simpa using periodic_circleMap 0 r 0
    by_cases hi : S i
    · simp only [hi, ↓reduceIte, hper]
      push_cast
      ring
    · simp only [hi, ↓reduceIte, hper]

private lemma w834567 {p : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), p s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, p (circleMap 0 r θ) := by
  obtain ⟨ε, hε, hp⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr θ
  refine hp ?_ (circleMap_ne_center hr.1.ne')
  simpa [abs_of_pos hr.1] using hr.2

theorem w939399 : w176467 := by
  intro w142551 w938648 n X _ U A T θ a hU hT hθ hA w183258 w856923
  classical
  obtain ⟨w118699, hr, w291618⟩ := hT
  obtain ⟨ρ₁, w784983, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds w856923)
  have w000881 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ ρ < ρ₁ ∧ ∀ i, w183258 i ≠ 0 → ρ ≤ ‖w183258 i‖ := by
    have hlt : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < ρ₁ := nhdsWithin_le_nhds (eventually_lt_nhds w784983)
    refine (eventually_mem_nhdsWithin.mono fun ρ (h : 0 < ρ) => h).and (hlt.and ?_)
    exact (eventually_all.2 fun i => by
        by_cases h0 : w183258 i = 0
        · exact Eventually.of_forall fun _ h => (h h0).elim
        · have hlt' : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < ‖w183258 i‖ := nhdsWithin_le_nhds (eventually_lt_nhds (norm_pos_iff.2 h0))
          exact hlt'.mono fun _ h _ => h.le)
  obtain ⟨ρ, w401770, w653026, w970267⟩ := w000881.exists
  let S : Fin n → Prop := fun i => 0 < a i ∧ w183258 i = 0
  let E := w500574 S
  let O := E ⁻¹' ball w183258 ρ
  let hh : v506607 n → ℂ := fun w => MvPolynomial.eval (E w) T.V.Δ
  let P := {w ∈ O | hh w ≠ 0}
  let x : v506607 n → X := T.ι ∘ E
  have w131366 : Continuous E := continuousOn_univ.mp (w912567 S).continuousOn
  have w610154 : ∀ w ∈ O, E w ∈ ball T.c (2 * T.r) := fun w hw => hball (ball_subset_ball w653026.le hw)
  have w878277 : ∀ w ∈ P, E w ∈ T.v202846 := fun w hw => ⟨w610154 w hw.1, hw.2⟩
  have w420667 : IsOpen O := isOpen_ball.preimage w131366
  have w803970 : Convex ℝ O := w227855 S w183258 ρ fun _ hi => hi.2
  have hdiff : DifferentiableOn ℂ hh O :=
    (((AnalyticOnNhd.eval_mvPolynomial T.V.Δ).comp (w912567 S) (mapsTo_univ _ _)).mono
      (subset_univ _)).differentiableOn
  have hxc : ContinuousOn x P := w291618.2.1.comp w131366.continuousOn w878277
  have w750111 : ∀ w ∈ O, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), hh (w + s • v) ≠ 0) →
      w218170 A.G A.π (fun s => x (w + s • v)) (· = 1) := by
    intro w hw v w573381
    have hD : w889499 T fun s => E (w + s • v) := by
      refine ⟨w624626 S w v, by simpa using w610154 w hw, ?_⟩
      have w494166 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), w + s • v ∈ O := by
        apply nhdsWithin_le_nhds
        have : ContinuousAt (fun s : ℂ => w + s • v) 0 := by fun_prop
        exact this.preimage_mem_nhds (by simpa using w420667.mem_nhds hw)
      filter_upwards [w573381, w494166] with s hs1 w344415
      exact ⟨w610154 _ w344415, hs1⟩
    obtain ⟨w691869, w472461⟩ := w938648 n X U T θ a _ hU ⟨w118699, hr, w291618⟩ hθ hD
    have w579418 : ∀ i, a i * analyticOrderNatAt (fun s : ℂ => E (w + s • v) i) 0 = 0 := by
      intro i
      rcases Nat.eq_zero_or_pos (a i) with ha | ha
      · simp [ha]
      have w713276 : E (w + (0 : ℂ) • v) i ≠ 0 := by
        simp only [zero_smul, add_zero, E, w500574]
        split_ifs with hS
        · exact exp_ne_zero _
        · have w694545 : w183258 i ≠ 0 := fun h => hS ⟨ha, h⟩
          have hd : dist (E w i) (w183258 i) < ρ := (dist_le_pi_dist _ _ i).trans_lt (mem_ball.mp hw)
          simp only [E, w500574, hS, ↓reduceIte] at hd
          intro h0
          rw [h0, dist_zero_left] at hd
          exact absurd (w970267 i w694545) (not_le.2 hd)
      have han : AnalyticAt ℂ (fun s : ℂ => E (w + s • v) i) 0 :=
        analyticAt_pi_iff.mp (w624626 S w v) i
      simp [analyticOrderNatAt, han.analyticOrderAt_eq_zero.mpr w713276]
    have hmono := hA _ _ w691869 w472461
    simp only [w579418, Nat.cast_zero, Finset.sum_const_zero, neg_zero, iff_true] at hmono
    exact hmono
  obtain ⟨z₀, hz₀⟩ := A.principal.surj (x 0) (mem_univ _)
  obtain ⟨w389685, hlift⟩ := w142551 n X A.Z A.G A.π x O hh A.principal w420667 w803970 hdiff hxc w750111
  obtain ⟨τ, w242877, -, w447500⟩ := hlift 0 z₀ hz₀
  have hshift : ∀ k : Fin n → ℕ, ∃ g : A.G, ∀ w ∈ P, τ (w035992 S k w) = g • τ w := by
    intro k
    by_cases w713276 : P.Nonempty
    · obtain ⟨w₀, hw₀⟩ := w713276
      have w141082 : MapsTo (w035992 S k) P P := by
        intro w hw
        simpa [P, O, hh, E, w884098] using hw
      obtain ⟨g, hg, -⟩ := A.principal.trans (τ w₀) (τ (w035992 S k w₀)) (mem_univ _)
        (by rw [w447500, w447500]; simp [x, E, w884098])
      refine ⟨g, fun w hw => w330848 A.principal w389685 (w242877.comp (w022739 S k).continuousOn w141082)
        ((A.principal.cont g).comp_continuousOn w242877) ?_ hw₀ hg.symm hw⟩
      intro w' _
      simp [w447500, A.principal.inv, x, E, w884098]
    · exact ⟨1, fun w hw => (w713276 ⟨w, hw⟩).elim⟩
  choose g hg using hshift
  refine ⟨ρ, w401770, fun v => g fun i => v i / a i, ?_⟩
  intro ζ hζ w939983
  obtain ⟨w518035, -, w611045⟩ := hζ
  have hk : w035992 S (fun i => a i * analyticOrderNatAt (fun s => ζ s i) 0 / a i) =
      w035992 S fun i => analyticOrderNatAt (fun s => ζ s i) 0 := by
    funext w i
    by_cases hS : S i
    · simp [w035992, hS, Nat.mul_div_cancel_left _ hS.1]
    · simp [w035992, hS]
  have hS : ∀ i, S i → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ s i ≠ 0 := by
    intro i hi
    obtain ⟨C, hC⟩ := hθ
    filter_upwards [w611045] with s hs h0
    have h1 := (hC _ hs).1
    rw [Ne, inv_eq_zero, Finset.prod_eq_zero_iff] at h1
    exact h1 ⟨i, Finset.mem_univ _, by rw [h0, zero_pow hi.1.ne']⟩
  have w752278 : ∀ᶠ s in 𝓝 (0 : ℂ), ζ s ∈ ball w183258 ρ :=
    w518035.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds w939983)
  unfold v298554.v858877
  filter_upwards [w442463 S ζ w518035 hS, w834567 (w611045.and (nhdsWithin_le_nhds w752278))]
    with r w463900 hr γ w056674 w006247 g' hg'
  obtain ⟨w, hwc, w105981, w503105⟩ := w463900
  have w057086 : ∀ θ, E (w θ) = ζ (circleMap 0 r θ) := w105981
  have hwP : ∀ θ, w θ ∈ P := fun θ => ⟨by simpa [O, w057086] using (hr θ).2, by simpa [hh, w057086] using (hr θ).1.2⟩
  have w107990 : ContinuousOn (fun θ => τ (w θ)) (Icc 0 (2 * Real.pi)) :=
    w242877.comp hwc.continuousOn fun θ _ => hwP θ
  have w797662 : ∀ θ, A.π (τ (w θ)) = T.ι (ζ (circleMap 0 r θ)) := fun θ => by simp [w447500, x, w057086]
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := left_mem_Icc.2 (by positivity)
  obtain ⟨h₀, hh₀, -⟩ := A.principal.trans (τ (w 0)) (γ 0) (mem_univ _) (by rw [w006247 0 h0, w797662]; rfl)
  have heq := w330848 A.principal isPreconnected_Icc w056674 ((A.principal.cont h₀).comp_continuousOn w107990)
    (fun θ hθ => by
      show A.π (γ θ) = A.π (h₀ • τ (w θ))
      rw [A.principal.inv, w006247 θ hθ, w797662]; rfl) h0 hh₀.symm
    (right_mem_Icc.2 (by positivity))
  have w890221 : τ (w (2 * Real.pi)) = g (fun i => a i * analyticOrderNatAt (fun s => ζ s i) 0 / a i) • τ (w 0) := by
    rw [w503105, ← hk]
    exact hg _ _ (hwP 0)
  rw [isConj_iff]
  refine ⟨h₀, ?_⟩
  have h1 : (h₀ * g fun i => a i * analyticOrderNatAt (fun s => ζ s i) 0 / a i) • τ (w 0) = (g' * h₀) • τ (w 0) := by
    rw [mul_smul, mul_smul, ← w890221, hh₀, ← hg', heq]
    rfl
  have h2 := (A.principal.trans (τ (w 0)) ((g' * h₀) • τ (w 0)) (mem_univ _) (A.principal.inv _ _)).unique h1 rfl
  rw [h2, mul_inv_cancel_right]

end w439130.w705092.w057328
