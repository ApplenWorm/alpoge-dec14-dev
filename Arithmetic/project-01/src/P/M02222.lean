import Mathlib

open MeasureTheory Metric Set Real
open scoped ENNReal

namespace w439130.w772194.w438592.w316825.w894708

private lemma w213729 {g : ℂ → ℂ} {c : ℂ} {r s : ℝ} (hr : 0 < r)
    (hrs : r < s) (hg : DifferentiableOn ℂ g (ball c s)) :
    2 * π * ‖g c‖ ^ 2 ≤ ∫ θ in Ioo (-π) π, ‖g (circleMap c r θ)‖ ^ 2 := by
  have w005232 : closedBall c r ⊆ ball c s := closedBall_subset_ball hrs
  have hd : DiffContOnCl ℂ (fun z => g z ^ 2) (ball c |r|) := by
    rw [abs_of_pos hr]
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball c hr.ne']
    exact (hg.mono w005232).pow 2
  have w850081 := hd.circleAverage
  rw [Real.circleAverage_def] at w850081
  have hint : ∫ θ in (0 : ℝ)..2 * π, g (circleMap c r θ) ^ 2 = (2 * π : ℝ) • g c ^ 2 := by
    rw [← w850081, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  have hper : ∫ θ in Ioo (-π) π, ‖g (circleMap c r θ)‖ ^ 2 =
      ∫ θ in (0 : ℝ)..2 * π, ‖g (circleMap c r θ)‖ ^ 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
    have hp : Function.Periodic (fun θ => ‖g (circleMap c r θ)‖ ^ 2) (2 * π) :=
      fun θ => by simp only [periodic_circleMap c r θ]
    have := hp.intervalIntegral_add_eq (-π) 0
    rw [zero_add] at this
    rw [← this]
    ring_nf
  rw [hper]
  calc 2 * π * ‖g c‖ ^ 2 = ‖∫ θ in (0 : ℝ)..2 * π, g (circleMap c r θ) ^ 2‖ := by
        rw [hint, norm_smul, norm_pow, Real.norm_of_nonneg (by positivity)]
    _ ≤ ∫ θ in (0 : ℝ)..2 * π, ‖g (circleMap c r θ) ^ 2‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by positivity)
    _ = ∫ θ in (0 : ℝ)..2 * π, ‖g (circleMap c r θ)‖ ^ 2 := by simp only [norm_pow]

private lemma w664513 {g : ℂ → ℂ} {c : ℂ} {s : ℝ} (hs : 0 < s)
    (hg : DifferentiableOn ℂ g (ball c s)) :
    ENNReal.ofReal (‖g c‖ ^ 2) * volume (ball c s) ≤
      ∫⁻ z in ball c s, ENNReal.ofReal (‖g z‖ ^ 2) := by
  classical
  set G : ℂ → ℝ≥0∞ := (ball c s).piecewise (fun z => ENNReal.ofReal (‖g z‖ ^ 2)) 0 with hG
  have w723505 : Measurable G := ContinuousOn.measurable_piecewise
    (ENNReal.continuous_ofReal.comp_continuousOn (hg.continuousOn.norm.pow 2))
    continuousOn_const measurableSet_ball
  have h1 : ∫⁻ z in ball c s, ENNReal.ofReal (‖g z‖ ^ 2) = ∫⁻ w, G (c + w) := by
    rw [lintegral_add_left_eq_self G c, ← lintegral_indicator measurableSet_ball]
    rfl
  have w690911 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 • G (c + Complex.polarCoord.symm p) := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).smul (w723505.comp ?_)
    simp only [Complex.polarCoord_symm_apply]
    exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
      c + (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I)).measurable
  rw [h1, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod _ w690911.aemeasurable]
  have hinner : ∀ r ∈ Ioo 0 s, ENNReal.ofReal r * ENNReal.ofReal (2 * π * ‖g c‖ ^ 2) ≤
      ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r • G (c + Complex.polarCoord.symm (r, θ)) := by
    intro r hr
    have hcont : Continuous fun θ => g (circleMap c r θ) :=
      (hg.mono (closedBall_subset_ball hr.2)).continuousOn.comp_continuous (continuous_circleMap c r)
        (fun θ => circleMap_mem_closedBall c hr.1.le θ)
    have heq : ∀ θ, G (c + Complex.polarCoord.symm (r, θ)) = ENNReal.ofReal (‖g (circleMap c r θ)‖ ^ 2) := by
      intro θ
      have w672386 : c + Complex.polarCoord.symm (r, θ) = circleMap c r θ := by
        simp [circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [w672386, hG, piecewise_eq_of_mem]
      rw [mem_ball, mem_sphere.1 (circleMap_mem_sphere c hr.1.le θ)]
      exact hr.2
    simp_rw [smul_eq_mul, heq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · exact ENNReal.ofReal_le_ofReal (w213729 hr.1 hr.2 hg)
    · exact ((hcont.norm.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    · exact ae_of_all _ fun θ => by positivity
  have w062432 : ∫⁻ r in Ioo 0 s, ENNReal.ofReal r = ENNReal.ofReal (s ^ 2 / 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hs.le, integral_id]
    · ring_nf
    · exact (continuous_id.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    · exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun r hr => hr.1.le)
  calc ENNReal.ofReal (‖g c‖ ^ 2) * volume (ball c s)
      = (∫⁻ r in Ioo 0 s, ENNReal.ofReal r) * ENNReal.ofReal (2 * π * ‖g c‖ ^ 2) := by
        rw [w062432, Complex.volume_ball, ← ENNReal.ofReal_pow hs.le, ← NNReal.coe_real_pi,
          ENNReal.ofReal_coe_nnreal.symm, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ = ∫⁻ r in Ioo 0 s, ENNReal.ofReal r * ENNReal.ofReal (2 * π * ‖g c‖ ^ 2) :=
        (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ r in Ioo 0 s, ∫⁻ θ in Ioo (-π) π,
          ENNReal.ofReal r • G (c + Complex.polarCoord.symm (r, θ)) :=
        setLIntegral_mono' measurableSet_Ioo hinner
    _ ≤ ∫⁻ r in Ioi 0, ∫⁻ θ in Ioo (-π) π,
          ENNReal.ofReal r • G (c + Complex.polarCoord.symm (r, θ)) :=
        lintegral_mono_set Ioo_subset_Ioi_self

private lemma w946930 {n : ℕ} {x : ℂ} {w : Fin n → ℂ} {y : Fin (n + 1) → ℂ} {s : ℝ}
    (hs : 0 < s) :
    (Fin.cons x w : Fin (n + 1) → ℂ) ∈ ball y s ↔ x ∈ ball (y 0) s ∧ w ∈ ball (Fin.tail y) s := by
  rw [ball_pi _ hs, ball_pi _ hs, mem_univ_pi, mem_univ_pi, Fin.forall_fin_succ]
  simp [Fin.tail]

theorem w577798 {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {y : Fin n → ℂ} {s : ℝ} (hs : 0 < s) (hf : DifferentiableOn ℂ f (ball y s)) :
    ENNReal.ofReal (‖f y‖ ^ 2) * volume (ball y s) ≤
      ∫⁻ z in ball y s, ENNReal.ofReal (‖f z‖ ^ 2) := by
  induction n with
  | zero =>
    have hb : ball y s = univ :=
      eq_univ_of_forall fun z => by rw [Subsingleton.elim z y]; exact mem_ball_self hs
    rw [hb, Measure.restrict_univ, ← lintegral_const]
    exact le_of_eq (lintegral_congr fun z => by rw [Subsingleton.elim z y])
  | succ n ih =>
    classical
    set F : (Fin (n + 1) → ℂ) → ℝ≥0∞ :=
      (ball y s).piecewise (fun z => ENNReal.ofReal (‖f z‖ ^ 2)) 0 with hF
    have w115941 : Measurable F := ContinuousOn.measurable_piecewise
      (ENNReal.continuous_ofReal.comp_continuousOn (hf.continuousOn.norm.pow 2))
      continuousOn_const measurableSet_ball
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0
    have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm e
    have hsymm : ∀ p : ℂ × (Fin n → ℂ), e.symm p = Fin.cons p.1 p.2 := by
      intro p
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']
    have h1 : ∫⁻ z in ball y s, ENNReal.ofReal (‖f z‖ ^ 2) =
        ∫⁻ x, ∫⁻ w, F (Fin.cons x w) := by
      rw [← lintegral_indicator measurableSet_ball, ← he.lintegral_comp_emb e.symm.measurableEmbedding,
        Measure.volume_eq_prod, lintegral_prod]
      · simp only [hsymm]
        rfl
      · exact (w115941.comp e.symm.measurable).aemeasurable
    set V := volume (ball (Fin.tail y) s)
    have w214075 : ∀ x : ℂ, Differentiable ℂ fun w : Fin n → ℂ => (Fin.cons x w : Fin (n + 1) → ℂ) := by
      intro x
      rw [differentiable_pi]
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]; fun_prop
      · simp only [Fin.cons_succ]; fun_prop
    have hinner : ∀ x, (ball (y 0) s).indicator
        (fun x => ENNReal.ofReal (‖f (Fin.cons x (Fin.tail y))‖ ^ 2) * V) x ≤ ∫⁻ w, F (Fin.cons x w) := by
      intro x
      by_cases hx : x ∈ ball (y 0) s
      · rw [indicator_of_mem hx]
        have hmaps : MapsTo (fun w : Fin n → ℂ => (Fin.cons x w : Fin (n + 1) → ℂ))
            (ball (Fin.tail y) s) (ball y s) := fun w hw => (w946930 hs).2 ⟨hx, hw⟩
        calc ENNReal.ofReal (‖f (Fin.cons x (Fin.tail y))‖ ^ 2) * V
            ≤ ∫⁻ w in ball (Fin.tail y) s, ENNReal.ofReal (‖f (Fin.cons x w)‖ ^ 2) :=
              ih (f := fun w => f (Fin.cons x w)) (hf.comp (w214075 x).differentiableOn hmaps)
          _ = ∫⁻ w in ball (Fin.tail y) s, F (Fin.cons x w) := by
              refine setLIntegral_congr_fun measurableSet_ball fun w hw => ?_
              rw [hF, piecewise_eq_of_mem _ _ _ (hmaps hw)]
          _ ≤ ∫⁻ w, F (Fin.cons x w) := setLIntegral_le_lintegral _ _
      · rw [indicator_of_notMem hx]
        exact zero_le
    have w099264 : DifferentiableOn ℂ (fun x => f (Fin.cons x (Fin.tail y))) (ball (y 0) s) := by
      have hd : Differentiable ℂ fun x : ℂ => (Fin.cons x (Fin.tail y) : Fin (n + 1) → ℂ) := by
        rw [differentiable_pi]
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cons_zero]; fun_prop
        · simp only [Fin.cons_succ]; fun_prop
      exact hf.comp hd.differentiableOn fun x hx =>
        (w946930 hs).2 ⟨hx, mem_ball_self hs⟩
    have hvol : volume (ball y s) = volume (ball (y 0) s) * V := by
      rw [MeasureTheory.volume_pi_ball _ hs, Fin.prod_univ_succ]
      exact congrArg _ (MeasureTheory.volume_pi_ball (Fin.tail y) hs).symm
    rw [h1, hvol, ← mul_assoc]
    calc ENNReal.ofReal (‖f y‖ ^ 2) * volume (ball (y 0) s) * V
        ≤ (∫⁻ x in ball (y 0) s, ENNReal.ofReal (‖f (Fin.cons x (Fin.tail y))‖ ^ 2)) * V := by
          gcongr
          have := w664513 hs w099264
          rwa [Fin.cons_self_tail] at this
      _ = ∫⁻ x in ball (y 0) s, ENNReal.ofReal (‖f (Fin.cons x (Fin.tail y))‖ ^ 2) * V :=
          (lintegral_mul_const' _ _ measure_ball_lt_top.ne).symm
      _ = ∫⁻ x, (ball (y 0) s).indicator
            (fun x => ENNReal.ofReal (‖f (Fin.cons x (Fin.tail y))‖ ^ 2) * V) x :=
          (lintegral_indicator measurableSet_ball _).symm
      _ ≤ ∫⁻ x, ∫⁻ w, F (Fin.cons x w) := lintegral_mono hinner

end w439130.w772194.w438592.w316825.w894708
