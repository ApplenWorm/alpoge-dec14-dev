import P.M35822

noncomputable section

open Set Filter Topology intervalIntegral MeasureTheory

namespace w439130.w772194.v795747.w197504

variable {N R : ℕ}

private def w894925 : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩

private def w746310 (X : v506607 N × v506607 R → (Fin N → C(Icc (0 : ℝ) 1, ℂ))) (p : v506607 N × v506607 R) : v506607 N :=
  fun l => X p l w894925

private def w238018 : (Fin N → C(Icc (0 : ℝ) 1, ℂ)) →L[ℂ] v506607 N :=
  ContinuousLinearMap.pi fun l => (ContinuousMap.evalCLM (R := ℂ) w894925).comp (ContinuousLinearMap.proj l)

private theorem w782781 (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (z : v506607 N) (a : ℂ) (c : v506607 R) :
    v279246 F z (a • c) = a • v279246 F z c := by
  funext l
  simp [v279246, Finset.mul_sum, mul_assoc]

private theorem w541529 (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : v506607 R) :
    Continuous fun z : v506607 N => v279246 F z c :=
  continuous_pi fun l => continuous_finsetSum _ fun i _ =>
    continuous_const.mul (MvPolynomial.continuous_eval (F i l))

private theorem w137182 {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : a * b ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩

section Family

variable {F : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {T ρ : ℝ}
  {X : v506607 N × v506607 R → (Fin N → C(Icc (0 : ℝ) 1, ℂ))}

private theorem w977707
    (hX : ∀ (y : v506607 N) (c : v506607 R), ‖y‖ < T → ‖c‖ < ρ →
      w864734.w634882 F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → w864734.w634882 F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (w864734.w634882 F (y, c)) (Metric.ball 0 (T + 1)))
    {y : v506607 N} {w : v506607 R} (hy : ‖y‖ < T) (hw : ‖w‖ < ρ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (l : Fin N) :
    X (y, (s : ℂ) • w) l w894925 = X (y, w) l ⟨s, hs⟩ := by
  obtain ⟨hfix, hnorm, -, -⟩ := hX y w hy hw
  generalize w099048 : X (y, w) = x at hfix hnorm ⊢
  let sc : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) :=
    ⟨fun τ => ⟨s * τ, mul_nonneg hs.1 τ.2.1, (w137182 hs τ.2).2⟩,
      (continuous_const.mul continuous_subtype_val).subtype_mk _⟩
  let z : Fin N → C(Icc (0 : ℝ) 1, ℂ) := fun m => (x m).comp sc
  have hT : 0 ≤ T + 1 := (norm_nonneg _).trans hnorm.le
  have hz : ‖z‖ ≤ T + 1 := by
    refine (pi_norm_le_iff_of_nonneg hT).2 fun m => (ContinuousMap.norm_le _ hT).2 fun τ => ?_
    exact (ContinuousMap.norm_coe_le_norm (x m) (sc τ)).trans ((norm_le_pi_norm x m).trans hnorm.le)
  have w221939 : ‖(s : ℂ) • w‖ < ρ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) hw
  have hfz : w864734.w634882 F (y, (s : ℂ) • w) z = z := by
    funext m
    ext τ
    rw [w864734.w866127]
    have w972444 : z m τ = x m ⟨s * τ, mul_nonneg hs.1 τ.2.1, (w137182 hs τ.2).2⟩ := rfl
    rw [w972444, ← hfix, w864734.w866127]
    congr 1
    simp only
    have key := smul_integral_comp_mul_left (a := 0) (b := (τ : ℝ))
      (f := fun u => v279246 F (fun m => x m (projIcc 0 1 zero_le_one u)) w m) s
    rw [mul_zero] at key
    rw [← key, ← intervalIntegral.integral_smul]
    refine integral_congr fun σ hσ => ?_
    rw [uIcc_of_le τ.2.1] at hσ
    have hσ1 : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, hσ.2.trans τ.2.2⟩
    have w564338 : s * σ ∈ Icc (0 : ℝ) 1 := w137182 hs hσ1
    have w167635 : (fun m => z m (projIcc 0 1 zero_le_one σ)) = fun m => x m (projIcc 0 1 zero_le_one (s * σ)) := by
      funext m
      rw [projIcc_of_mem _ hσ1, projIcc_of_mem _ w564338]
      rfl
    simp only [w167635, w782781, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  have := (hX y _ hy w221939).2.2.1 z hz hfz
  rw [← this]
  show x l (sc w894925) = x l ⟨s, hs⟩
  congr 1
  exact Subtype.ext (mul_one s)

private theorem w152731
    (hX : ∀ (y : v506607 N) (c : v506607 R), ‖y‖ < T → ‖c‖ < ρ →
      w864734.w634882 F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → w864734.w634882 F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (w864734.w634882 F (y, c)) (Metric.ball 0 (T + 1)))
    {y : v506607 N} {w : v506607 R} (hy : ‖y‖ < T) (hw : ‖w‖ < ρ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    w746310 X (y, (s : ℂ) • w) = fun l => X (y, w) l (projIcc 0 1 zero_le_one s) := by
  funext l
  rw [projIcc_of_mem _ hs]
  exact w977707 hX hy hw s hs l

private theorem w571887
    (hX : ∀ (y : v506607 N) (c : v506607 R), ‖y‖ < T → ‖c‖ < ρ →
      w864734.w634882 F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → w864734.w634882 F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (w864734.w634882 F (y, c)) (Metric.ball 0 (T + 1)))
    {y : v506607 N} {w : v506607 R} (hy : ‖y‖ < T) (hw : ‖w‖ < ρ) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => w746310 X (y, (s : ℂ) • w)) (v279246 F (w746310 X (y, (s₀ : ℂ) • w)) w) s₀ := by
  obtain ⟨hfix, -, -, -⟩ := hX y w hy hw
  let f : Fin N → ℝ → ℂ := fun l u => v279246 F (fun m => X (y, w) m (projIcc 0 1 zero_le_one u)) w l
  have hf : ∀ l, Continuous (f l) := fun l =>
    (continuous_apply l).comp ((w541529 F w).comp
      (continuous_pi fun m => (X (y, w) m).continuous.comp continuous_projIcc))
  have heq : (fun s : ℝ => w746310 X (y, (s : ℂ) • w)) =ᶠ[𝓝 s₀] fun s => fun l => y l + ∫ u in (0 : ℝ)..s, f l u := by
    filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2] with s hs
    rw [w152731 hX hy hw s (Ioo_subset_Icc_self hs)]
    funext l
    rw [← hfix, w864734.w866127, projIcc_of_mem _ (Ioo_subset_Icc_self hs)]
  have hd : HasDerivAt (fun s : ℝ => fun l => y l + ∫ u in (0 : ℝ)..s, f l u) (fun l => f l s₀) s₀ :=
    hasDerivAt_pi.2 fun l => ((hf l).integral_hasStrictDerivAt 0 s₀).hasDerivAt.const_add (y l)
  have w107972 : (fun l => f l s₀) = v279246 F (w746310 X (y, (s₀ : ℂ) • w)) w := by
    rw [w152731 hX hy hw s₀ (Ioo_subset_Icc_self hs₀)]
  rw [← w107972]
  exact hd.congr_of_eventuallyEq heq

end Family

theorem w014222 (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (T ρ : ℝ) (hρ : 0 < ρ)
    (X : v506607 N × v506607 R → (Fin N → C(Set.Icc (0 : ℝ) 1, ℂ)))
    (hX : ∀ (y : v506607 N) (c : v506607 R), ‖y‖ < T → ‖c‖ < ρ →
      w864734.w634882 F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → w864734.w634882 F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (w864734.w634882 F (y, c)) (Metric.ball 0 (T + 1)))
    (han : ∀ (y : v506607 N) (c : v506607 R), ‖y‖ < T → ‖c‖ < ρ → AnalyticAt ℂ X (y, c)) :
    (∀ y : v506607 N, ‖y‖ < T → (fun l => X (y, 0) l ⟨1, Set.right_mem_Icc.2 zero_le_one⟩) = y) ∧
    ∀ (y : v506607 N) (c : v506607 R) (t : ℂ), ‖y‖ < T → ‖t • c‖ < ρ / 2 →
      HasDerivAt (fun s : ℂ => fun l => X (y, s • c) l ⟨1, Set.right_mem_Icc.2 zero_le_one⟩)
        (v279246 F (fun l => X (y, t • c) l ⟨1, Set.right_mem_Icc.2 zero_le_one⟩) c) t := by
  have hE : ∀ (y : v506607 N) (c : v506607 R), ‖y‖ < T → ‖c‖ < ρ → AnalyticAt ℂ (w746310 X) (y, c) := fun y c hy hc =>
    (w238018.analyticAt _).comp (han y c hy hc)
  refine ⟨fun y hy => ?_, fun y c t hy htc => ?_⟩
  · have h0 : ‖(0 : v506607 R)‖ < ρ := by simpa using hρ
    funext l
    obtain ⟨hfix, -⟩ := hX y 0 hy h0
    rw [← hfix, w864734.w866127]
    simp [v279246]
  have hchain : ∀ t : ℂ, ‖t • c‖ < ρ →
      HasDerivAt (fun s : ℂ => w746310 X (y, s • c)) (fderiv ℂ (w746310 X) (y, t • c) (0, c)) t := by
    intro t ht
    have w660186 : HasDerivAt (fun s : ℂ => (y, s • c)) ((0 : v506607 N), c) t := by
      simpa using (hasDerivAt_const t y).prodMk ((hasDerivAt_id t).smul_const c)
    exact (hE y _ hy ht).differentiableAt.hasFDerivAt.comp_hasDerivAt t w660186
  have w606246 : ∀ w : v506607 R, ‖w‖ < ρ → ∀ s₀ ∈ Ioo (0 : ℝ) 1,
      fderiv ℂ (w746310 X) (y, (s₀ : ℂ) • w) (0, w) = v279246 F (w746310 X (y, (s₀ : ℂ) • w)) w := by
    intro w hw s₀ hs₀
    have w221939 : ‖(s₀ : ℂ) • w‖ < ρ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs₀.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs₀.2.le) hw
    have w660186 : HasDerivAt (fun s : ℝ => (y, (s : ℂ) • w)) ((0 : v506607 N), w) s₀ := by
      simpa using (hasDerivAt_const s₀ y).prodMk (((hasDerivAt_id s₀).ofReal_comp).smul_const w)
    have h1 := ((hE y _ hy w221939).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s₀ w660186
    exact h1.unique (w571887 hX hy hw hs₀)
  have w713276 : ∀ t : ℂ, t ≠ 0 → ‖t • c‖ < ρ / 2 →
      HasDerivAt (fun s : ℂ => w746310 X (y, s • c)) (v279246 F (w746310 X (y, t • c)) c) t := by
    intro t ht htc
    have w918140 : ‖t • c‖ < ρ := htc.trans (half_lt_self hρ)
    refine (hchain t w918140).congr_deriv ?_
    have hw : ‖((2 : ℂ) * t) • c‖ < ρ := by
      rw [← smul_smul, norm_smul]
      norm_num
      linarith
    have w117673 : (((1 / 2 : ℝ) : ℂ)) • (((2 : ℂ) * t) • c) = t • c := by
      rw [smul_smul]; congr 1; push_cast; ring
    have h := w606246 _ hw (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [w117673, w782781] at h
    have w387345 : ((0 : v506607 N), ((2 : ℂ) * t) • c) = ((2 : ℂ) * t) • ((0 : v506607 N), c) := by simp
    rw [w387345, map_smul] at h
    exact smul_right_injective _ (mul_ne_zero two_ne_zero ht) h
  by_cases ht : t = 0
  · subst ht
    set G := fun s : ℂ => w746310 X (y, s • c) with hG
    have w501297 : ‖(0 : ℂ) • c‖ < ρ := by simpa using hρ
    have w118007 : AnalyticAt ℂ G 0 := by
      have w660186 : AnalyticAt ℂ (fun s : ℂ => (y, s • c)) 0 :=
        analyticAt_const.prod (analyticAt_id.smul analyticAt_const)
      have hcomp : G = w746310 X ∘ fun s : ℂ => (y, s • c) := rfl
      rw [hcomp]
      exact (hE y _ hy w501297).comp_of_eq w660186 (by simp)
    have w305252 : Tendsto (deriv G) (𝓝[≠] 0) (𝓝 (deriv G 0)) :=
      w118007.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have w602443 : Tendsto (fun s => v279246 F (G s) c) (𝓝[≠] 0) (𝓝 (v279246 F (G 0) c)) :=
      ((w541529 F c).continuousAt.comp w118007.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    have w740289 : ∀ᶠ s : ℂ in 𝓝 0, ‖s • c‖ < ρ / 2 := by
      have hcont : Continuous fun s : ℂ => ‖s • c‖ := (continuous_id.smul continuous_const).norm
      exact hcont.continuousAt.eventually (gt_mem_nhds (by simpa using half_pos hρ))
    have heq : deriv G =ᶠ[𝓝[≠] 0] fun s => v279246 F (G s) c := by
      filter_upwards [nhdsWithin_le_nhds w740289, self_mem_nhdsWithin] with s hs hs0
      exact (w713276 s hs0 hs).deriv
    have hD : deriv G 0 = v279246 F (G 0) c := tendsto_nhds_unique (w305252.congr' heq) w602443
    have := hchain 0 w501297
    rw [this.deriv.symm.trans hD] at this
    exact this
  · exact w713276 t ht htc

end w439130.w772194.v795747.w197504
