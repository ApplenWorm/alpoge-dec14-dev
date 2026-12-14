import P.M51216

open Set Filter Topology Metric Complex

namespace w439130.w705092.w057328

theorem w828039 : w300493 := by
  intro X Z G _ _ _ _ p σ r hP hσ hC
  choose pre hpre using fun x : X => hP.surj x (mem_univ x)
  rcases le_or_gt r 0 with hr | hr
  · refine ⟨fun s => pre (σ s), ?_, fun s => hpre _⟩
    rw [ball_eq_empty.mpr hr, empty_sdiff]
    exact continuousOn_empty _
  set H : Set ℂ := {w | w.re < Real.log r} with hH
  have w690160 : IsOpen H := isOpen_lt continuous_re continuous_const
  have w354342 : ∀ w ∈ H, exp w ∈ ball (0 : ℂ) r \ {0} := by
    intro w hw
    refine ⟨?_, exp_ne_zero w⟩
    rw [mem_ball_zero_iff, norm_exp]
    calc Real.exp w.re < Real.exp (Real.log r) := Real.exp_lt_exp.mpr hw
      _ = r := Real.exp_log hr
  have w713276 : ∀ s ∈ ball (0 : ℂ) r \ {0}, s ≠ 0 := fun s hs => by simpa using hs.2
  have w463900 : ∀ s ∈ ball (0 : ℂ) r \ {0}, log s ∈ H := by
    intro s hs
    have h := hs.1
    rw [mem_ball_zero_iff] at h
    show (log s).re < Real.log r
    rw [log_re]
    exact Real.log_lt_log (norm_pos_iff.mpr (w713276 s hs)) h
  have hmem : ((Real.log r - 1 : ℝ) : ℂ) ∈ H := by simp [hH]
  have : ContractibleSpace H := (convex_halfSpace_re_lt (Real.log r)).contractibleSpace ⟨_, hmem⟩
  have : LocallyPathConnectedSpace H := w690160.locallyPathConnectedSpace
  have w511153 : IsCoveringMap p := isCoveringMap_iff_isCoveringMapOn_univ.mpr hP.covering
  let f : C(H, X) := ⟨fun w => σ (exp w),
    hσ.comp_continuous (continuous_exp.comp continuous_subtype_val) fun w => w354342 w w.2⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := w511153.existsUnique_continuousMap_lifts f ⟨_, hmem⟩ (pre _) (hpre _)
  have w168374 : ∀ w : H, p (F w) = σ (exp w) := fun w => congr_fun hF w
  have hT : ∀ w ∈ H, w + 2 * Real.pi * I ∈ H := fun w hw => by simpa [hH] using hw
  let T : H → H := fun w => ⟨w + 2 * Real.pi * I, hT w w.2⟩
  have w236722 : Continuous T := (continuous_subtype_val.add continuous_const).subtype_mk _
  have w337249 : ∀ w : H, p (F (T w)) = p (F w) := fun w => by
    rw [w168374, w168374]
    exact congrArg σ (exp_periodic w.1)
  obtain ⟨g, hg, -⟩ := hP.trans (F ⟨_, hmem⟩) (F (T ⟨_, hmem⟩)) (mem_univ _) (w337249 _)
  have hshift : ∀ w, F (T w) = g • F w := by
    have := w511153.eq_of_comp_eq (F.continuous.comp w236722) ((hP.cont g).comp F.continuous)
      (funext fun w => by simp only [Function.comp_apply, hP.inv, w337249]) ⟨_, hmem⟩ hg.symm
    exact fun w => congr_fun this w
  obtain ⟨ρ, w206356, w401770, hρr⟩ := (hC.and (Ioo_mem_nhdsGT hr)).exists
  have w460145 : ∀ θ : ℝ, (Real.log ρ : ℂ) + θ * I ∈ H := fun θ => by
    simpa [hH] using Real.log_lt_log w401770 hρr
  let γ : ℝ → Z := fun θ => F ⟨_, w460145 θ⟩
  have w056674 : Continuous γ :=
    F.continuous.comp ((continuous_const.add (continuous_ofReal.mul continuous_const)).subtype_mk _)
  have hg1 : g = 1 := by
    refine w206356 γ w056674.continuousOn (fun θ _ => ?_) g ?_
    · show p (F _) = _
      rw [w168374]
      congr 1
      rw [circleMap, exp_add, ← ofReal_exp, Real.exp_log w401770, zero_add]
    · have : (⟨_, w460145 (2 * Real.pi)⟩ : H) = T ⟨_, w460145 0⟩ := Subtype.ext (by
        simp only [T]
        push_cast
        ring)
      show F _ = g • F _
      rw [this, hshift]
  classical
  let w214145 : ℂ → Z := fun w => if h : w ∈ H then F ⟨w, h⟩ else pre (σ 0)
  have w656536 : ∀ w (h : w ∈ H), w214145 w = F ⟨w, h⟩ := fun w h => dite_eq_left h
  have w826622 : Function.Periodic w214145 (2 * Real.pi * I) := by
    intro w
    by_cases h : w ∈ H
    · rw [w656536 w h, w656536 _ (hT w h)]
      have := hshift ⟨w, h⟩
      rwa [hg1, one_smul] at this
    · have h' : w + 2 * Real.pi * I ∉ H := by simpa [hH] using h
      simp only [w214145, dite_eq_right h, dite_eq_right h']
  have w539074 : ContinuousOn w214145 H := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    funext w
    exact w656536 w w.2
  let τ : ℂ → Z := fun s => if s ∈ ball (0 : ℂ) r \ {0} then w214145 (log s) else pre (σ s)
  have hτ : ∀ s ∈ ball (0 : ℂ) r \ {0}, τ s = w214145 (log s) := fun s hs => ite_eq_left hs
  have w452255 : ∀ w ∈ H, τ (exp w) = w214145 w := by
    intro w hw
    rw [hτ _ (w354342 w hw)]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp (exp_log (exp_ne_zero w))
    rw [hn, w826622.int_mul n w]
  refine ⟨τ, ?_, fun s => ?_⟩
  · have hD : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
    rw [continuousOn_open_iff hD]
    intro t ht
    have : ball (0 : ℂ) r \ {0} ∩ τ ⁻¹' t = exp '' (H ∩ w214145 ⁻¹' t) := by
      ext s
      constructor
      · rintro ⟨hs, hst⟩
        refine ⟨log s, ⟨w463900 s hs, ?_⟩, exp_log (w713276 s hs)⟩
        show w214145 (log s) ∈ t
        rw [← hτ s hs]
        exact hst
      · rintro ⟨w, ⟨hw, hwt⟩, rfl⟩
        refine ⟨w354342 w hw, ?_⟩
        show τ (exp w) ∈ t
        rw [w452255 w hw]
        exact hwt
    rw [this]
    exact isOpenMap_exp _ ((continuousOn_open_iff w690160).mp w539074 t ht)
  · by_cases hs : s ∈ ball (0 : ℂ) r \ {0}
    · rw [hτ s hs, w656536 _ (w463900 s hs), w168374]
      exact congrArg σ (exp_log (w713276 s hs))
    · simp only [τ, ite_eq_right hs, hpre]

end w439130.w705092.w057328
