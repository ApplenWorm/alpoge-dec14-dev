import P.M11240

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194.w167985

open w439130.w772194

section w877762

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma w456668 {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (fderiv ℝ f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

private lemma w931118 {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (y v : E) :
    w292380 (fun z => f z + g z) y v = w292380 f y v + w292380 g y v := by
  have h : (fderiv ℝ fun z => f z + g z) = fun z => fderiv ℝ f z + fderiv ℝ g z :=
    funext fun z => fderiv_add (hf.differentiable (by norm_num) z) (hg.differentiable (by norm_num) z)
  have h2 : fderiv ℝ (fun z => fderiv ℝ f z + fderiv ℝ g z) y =
      fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y :=
    fderiv_add (w456668 hf y) (w456668 hg y)
  simp only [w292380, h, h2, add_apply]
  ring

private lemma w217549 {f : E → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (y v : E) :
    w292380 (fun z => c * f z) y v = c * w292380 f y v := by
  have h : (fderiv ℝ fun z => c * f z) = fun z => c • fderiv ℝ f z :=
    funext fun z => fderiv_const_mul (hf.differentiable (by norm_num) z) c
  have h2 : fderiv ℝ (fun z => c • fderiv ℝ f z) y = c • fderiv ℝ (fderiv ℝ f) y :=
    fderiv_const_smul (w456668 hf y) c
  simp only [w292380, h, h2, smul_apply, smul_eq_mul]
  ring

private lemma w904846 (f : E → ℝ) (c : ℝ) (y v : E) :
    w292380 (fun z => f z + c) y v = w292380 f y v := by
  have h : (fderiv ℝ fun z => f z + c) = fderiv ℝ f := funext fun z => fderiv_add_const c
  simp only [w292380, h]

private lemma w664911 : (fun c : ℂ => c.re) = ⇑reCLM := funext fun c => (reCLM_apply c).symm

private lemma w132693 (x u : ℂ) : w292380 (fun c : ℂ => c.re) x u = 0 := by
  have h : fderiv ℝ (fun c : ℂ => c.re) = fun _ => reCLM := by
    rw [w664911]; exact funext fun _ => reCLM.fderiv
  simp [w292380, h]

end w877762

private lemma w584610 {ι : Type} [Fintype ι] (u : ι → ℂ) : 0 ≤ w142498 u :=
  Finset.sum_nonneg fun i _ => by positivity

private lemma w612437 {n : ℕ} (u : v506607 n) : ‖u‖ ^ 2 ≤ w142498 u := by
  have h : ‖u‖ ≤ Real.sqrt (w142498 u) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun k => ‖u k‖ ^ 2) (fun k _ => by positivity) (Finset.mem_univ i)
  calc ‖u‖ ^ 2 ≤ Real.sqrt (w142498 u) ^ 2 := by gcongr
    _ = w142498 u := Real.sq_sqrt (w584610 u)

private lemma w047211 (c : ℂ) : w142498 (fun _ : Fin 1 => c) = ‖c‖ ^ 2 := by
  simp [w142498]

private lemma w069511 {ι : Type} [Fintype ι] : ContDiff ℝ ∞ (w142498 : (ι → ℂ) → ℝ) := by
  unfold w142498
  refine ContDiff.sum fun i _ => ?_
  exact (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)


private lemma w953826 : (2 : WithTop ℕ∞) ≤ ∞ := by
  exact WithTop.coe_le_coe.2 le_top

theorem w444886 (hL : w566298) {n : ℕ} {Ω : Set (v506607 n)} {w : v506607 n → ℝ}
    (w976298 : IsOpen Ω) (hw : w668776 Ω w) (ht : w871701 Ω w) {y v : v506607 n} (w573381 : v ≠ 0)
    (hD : ∀ ζ ∈ closedBall (0 : ℂ) 1, y + ζ • v ∈ Ω) (P : Polynomial ℂ)
    (hP : ∀ ζ ∈ sphere (0 : ℂ) 1, w (y + ζ • v) ≤ (P.eval ζ).re) : w y ≤ (P.eval 0).re := by
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    exact w573381 (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  set L : v506607 n →L[ℂ] ℂ := (v j)⁻¹ • ContinuousLinearMap.proj j with w842274
  have w980278 : L v = 1 := by simp [w842274, hj]
  set T : v506607 n →L[ℂ] v506607 n := ContinuousLinearMap.id ℂ (v506607 n) - L.smulRight v with w954161
  have w933533 : T v = 0 := by simp [w954161, w980278]
  set Lp : v506607 n →L[ℂ] v506607 1 := ContinuousLinearMap.pi fun _ => L with w901772
  have hsub : ∀ z, z - y = (L z - L y) • v + (T z - T y) := by
    intro z
    simp only [w954161, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, sub_smul]
    abel
  have hdist : ∀ z, dist z (y + (L z - L y) • v) = ‖T z - T y‖ := by
    intro z
    rw [dist_eq_norm]
    congr 1
    rw [sub_add_eq_sub_sub, hsub z]
    abel
  have hLp : ∀ z, w142498 (Lp z - Lp y) = ‖L z - L y‖ ^ 2 := by
    intro z
    have : Lp z - Lp y = fun _ => L z - L y := funext fun _ => by simp [w901772]
    rw [this, w047211]
  set m := (w y - (P.eval 0).re) / 2 with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  have w058356 : IsCompact ((fun ζ : ℂ => y + ζ • v) '' closedBall 0 1) :=
    (isCompact_closedBall 0 1).image (by fun_prop)
  have w838659 : (fun ζ : ℂ => y + ζ • v) '' closedBall 0 1 ⊆ Ω := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hD ζ hζ
  obtain ⟨δ0, w522544, w690632⟩ := w058356.exists_thickening_subset_open w976298 w838659
  set G : v506607 n → ℝ := fun z => (P.eval (L z - L y)).re with hG
  have w568790 : Continuous G := Complex.continuous_re.comp (P.continuous.comp (by fun_prop))
  have w594631 : UpperSemicontinuousOn (fun z => w z + -G z) Ω :=
    hw.1.add w568790.neg.continuousOn.upperSemicontinuousOn
  obtain ⟨u, hu, w729732⟩ := upperSemicontinuousOn_iff_preimage_Iio.1 w594631 m
  have w190810 : IsCompact ((fun ζ : ℂ => y + ζ • v) '' sphere 0 1) :=
    (isCompact_sphere 0 1).image (by fun_prop)
  have w634210 : (fun ζ : ℂ => y + ζ • v) '' sphere 0 1 ⊆ Ω ∩ u := by
    rintro _ ⟨ζ, hζ, rfl⟩
    rw [← w729732]
    refine ⟨hD ζ (sphere_subset_closedBall hζ), ?_⟩
    have w901455 : L (y + ζ • v) - L y = ζ := by simp [w980278]
    show w _ + -G _ < m
    simp only [hG, w901455]
    linarith [hP ζ hζ]
  obtain ⟨w930011, hδ1, w018494⟩ := w190810.exists_thickening_subset_open (w976298.inter hu) w634210
  set η := min δ0 w930011 / 2 with w978582
  have w458178 : 0 < η := by rw [w978582]; exact half_pos (lt_min w522544 hδ1)
  have w327505 : η < δ0 := by rw [w978582]; linarith [min_le_left δ0 w930011]
  have w884805 : η < w930011 := by rw [w978582]; linarith [min_le_right δ0 w930011]
  set K := {z : v506607 n | ‖L z - L y‖ ≤ 1 ∧ ‖T z - T y‖ ≤ η} with w423438
  have w275887 : y ∈ K := by simp [w423438, w458178.le]
  have w099806 : K ⊆ Ω := by
    intro z hz
    apply w690632
    rw [mem_thickening_iff]
    exact ⟨y + (L z - L y) • v, ⟨L z - L y, by simpa using hz.1, rfl⟩, by rw [hdist]; linarith [hz.2]⟩
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · show IsClosed ({z : v506607 n | ‖L z - L y‖ ≤ 1} ∩ {z : v506607 n | ‖T z - T y‖ ≤ η})
      exact (isClosed_le (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const)
    · refine (isBounded_closedBall (x := y) (r := ‖v‖ + η)).subset fun z hz => ?_
      rw [mem_closedBall, dist_eq_norm, hsub z]
      calc ‖(L z - L y) • v + (T z - T y)‖ ≤ ‖L z - L y‖ * ‖v‖ + ‖T z - T y‖ :=
            (norm_add_le _ _).trans (by rw [norm_smul])
        _ ≤ 1 * ‖v‖ + η := by gcongr; exacts [hz.1, hz.2]
        _ = ‖v‖ + η := by ring
  obtain ⟨q, w469301, hq⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨y, w275887⟩ hKc (hw.1.mono w099806)
  obtain ⟨R, hR⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    P.continuous.continuousOn
  have hGK : ∀ z ∈ K, -R ≤ G z := by
    intro z hz
    have h1 := hR (L z - L y) (by simpa using hz.1)
    have h2 := Complex.abs_re_le_norm (P.eval (L z - L y))
    simp only [hG]
    linarith [neg_abs_le (P.eval (L z - L y)).re]
  set ε := m / 2 with hε
  set A := (|w q| + |R| + m) / η ^ 2 with hA
  have w671926 : 0 ≤ A := by rw [hA]; positivity
  have w273629 : A * η ^ 2 = |w q| + |R| + m := by rw [hA]; field_simp
  set f2 : v506607 n → ℝ := fun z => w142498 (Lp z - Lp y) with hf2
  set w207706 : v506607 n → ℝ := fun z => w142498 (T z - T y) with w698407
  set ψ : v506607 n → ℝ := fun z => G z + -ε * f2 z + A * w207706 z + ε with hψ
  have hPs : ContDiff ℝ ∞ (fun c : ℂ => P.eval c) := (P.differentiable.contDiff).restrict_scalars ℝ
  have w391614 : ContDiff ℝ ∞ G := by
    have h1 : ContDiff ℝ ∞ (fun z : v506607 n => L z - L y) :=
      (L.restrictScalars ℝ).contDiff.sub contDiff_const
    exact reCLM.contDiff.comp (hPs.comp h1)
  have w596912 : ContDiff ℝ ∞ f2 := w069511.comp ((Lp.restrictScalars ℝ).contDiff.sub contDiff_const)
  have w955661 : ContDiff ℝ ∞ w207706 := w069511.comp ((T.restrictScalars ℝ).contDiff.sub contDiff_const)
  have hψs : ContDiff ℝ ∞ ψ := ((w391614.add (contDiff_const.mul w596912)).add (contDiff_const.mul w955661)).add
    contDiff_const
  have w052155 : ∀ p, w292380 ψ p v = -ε := by
    intro p
    have two : ∀ f : v506607 n → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ 2 f := fun f hf => hf.of_le w953826
    have w736210 : w292380 G p v = 0 := by
      have hga : AnalyticAt ℂ ((fun c => P.eval c) ∘ fun z : v506607 n => L z - L y) p :=
        (P.differentiable.analyticAt _).comp ((L.analyticAt p).sub analyticAt_const)
      have := hL.2.1 (v506607 n) ℂ (fun c : ℂ => c.re) (fun z => P.eval (L z - L y)) p v
        (reCLM.contDiff.contDiffAt.of_le w953826 |>.congr_of_eventuallyEq
          (Eventually.of_forall fun c => (reCLM_apply c))) hga
      rw [w132693] at this
      exact this
    have w782566 : w292380 f2 p v = 1 := by
      change w292380 (w142498 ∘ fun z => Lp z - Lp y) p v = 1
      have hga : AnalyticAt ℂ (fun z : v506607 n => Lp z - Lp y) p := (Lp.analyticAt p).sub analyticAt_const
      have := hL.2.1 (v506607 n) (v506607 1) w142498 (fun z => Lp z - Lp y) p v
        ((w069511.of_le w953826).contDiffAt) hga
      have hd : fderiv ℂ (fun z : v506607 n => Lp z - Lp y) p v = fun _ => 1 := by
        rw [fderiv_sub_const, Lp.fderiv]
        funext i
        simp [w901772, w980278]
      rw [hd, (hL.2.2.2 1 _ _).1, w047211] at this
      simpa using this
    have w597030 : w292380 w207706 p v = 0 := by
      change w292380 (w142498 ∘ fun z => T z - T y) p v = 0
      have hga : AnalyticAt ℂ (fun z : v506607 n => T z - T y) p := (T.analyticAt p).sub analyticAt_const
      have := hL.2.1 (v506607 n) (v506607 n) w142498 (fun z => T z - T y) p v
        ((two _ w069511).contDiffAt) hga
      have hd : fderiv ℂ (fun z : v506607 n => T z - T y) p v = 0 := by
        rw [fderiv_sub_const, T.fderiv, w933533]
      rw [hd, (hL.2.2.2 n _ _).1] at this
      simpa [w142498] using this
    rw [hψ, w904846, w931118 (two _ (w391614.add (contDiff_const.mul w596912))) (two _ (contDiff_const.mul w955661)),
      w931118 (two _ w391614) (two _ (contDiff_const.mul w596912)), w217549 (two _ w596912),
      w217549 (two _ w955661), w736210, w782566, w597030]
    ring
  have w734630 : (w - ψ) = fun z => w z + -ψ z := funext fun z => by simp [sub_eq_add_neg]
  have w344676 : UpperSemicontinuousOn (fun z => w z + -ψ z) K :=
    (hw.1.mono w099806).add hψs.continuous.neg.continuousOn.upperSemicontinuousOn
  obtain ⟨p, w859421, hp⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨y, w275887⟩ hKc w344676
  have w742733 : ψ y = (P.eval 0).re + ε := by simp [hψ, hG, hf2, w698407, w142498]
  have hpy : w y + -ψ y ≤ w p + -ψ p := isMaxOn_iff.1 hp y w275887
  have w000421 : G p + -ε * ‖L p - L y‖ ^ 2 + A * w142498 (T p - T y) + ε = ψ p := by simp [hψ, hf2, w698407, hLp]
  have w724563 := w584610 (T p - T y)
  have hζ1 : ‖L p - L y‖ < 1 := by
    refine lt_of_le_of_ne w859421.1 fun heq => ?_
    have hpV : p ∈ Ω ∩ u := by
      apply w018494
      rw [mem_thickening_iff]
      exact ⟨y + (L p - L y) • v, ⟨L p - L y, by simpa using heq, rfl⟩, by rw [hdist]; linarith [w859421.2]⟩
    have hlt' : w p + -G p < m := by
      have : p ∈ Ω ∩ (fun z => w z + -G z) ⁻¹' Iio m := by rw [w729732]; exact hpV
      exact this.2
    rw [heq, one_pow, mul_one] at w000421
    have w004267 := mul_nonneg w671926 w724563
    linarith
  have w857782 : ‖T p - T y‖ < η := by
    refine lt_of_le_of_ne w859421.2 fun heq => ?_
    have h1 : η ^ 2 ≤ w142498 (T p - T y) := heq ▸ w612437 _
    have h2 : A * η ^ 2 ≤ A * w142498 (T p - T y) := mul_le_mul_of_nonneg_left h1 w671926
    have h3 : ‖L p - L y‖ ^ 2 ≤ 1 := by
      have := w859421.1
      nlinarith [norm_nonneg (L p - L y)]
    have h4 := hGK p w859421
    have h5 : w p ≤ w q := isMaxOn_iff.1 hq p w859421
    have w911673 := le_abs_self (w q)
    have h7 := le_abs_self R
    have w376869 : ε * ‖L p - L y‖ ^ 2 ≤ ε * 1 := mul_le_mul_of_nonneg_left h3 (by rw [hε]; linarith)
    rw [neg_mul] at w000421
    linarith
  have w379275 : K ∈ 𝓝 p := by
    have hUo : IsOpen ({z : v506607 n | ‖L z - L y‖ < 1} ∩ {z : v506607 n | ‖T z - T y‖ < η}) :=
      (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)
    exact Filter.mem_of_superset (hUo.mem_nhds ⟨hζ1, w857782⟩) fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hloc : IsLocalMax (w - ψ) p := by rw [w734630]; exact hp.isLocalMax w379275
  have := ht p (w099806 w859421) ψ hψs hloc v
  rw [w052155 p] at this
  linarith

end w439130.w772194.w167985
