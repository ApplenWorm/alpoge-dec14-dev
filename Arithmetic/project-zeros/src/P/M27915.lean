module

public import P.M04716
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace w920300

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace w777974

noncomputable def w075430 (T : ℝ) (F : G → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ τ : G, ‖w857576 T (F τ) t‖ ^ 2

theorem w993331 (T : ℝ) (F : G → ℝ → ℝ) (t : ℝ) : 0 ≤ w075430 T F t :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem w036244 {T : ℝ} {F : ℝ → ℝ}
    (hF : IntervalIntegrable F volume 0 T) (t : ℝ) :
    IntervalIntegrable (fun u => (F u : ℂ) * cexp (t * u * I)) volume 0 T :=
  IntervalIntegrable.mul_continuousOn
    (⟨hF.1.ofReal, hF.2.ofReal⟩ : IntervalIntegrable (fun u => (F u : ℂ)) volume 0 T) (by fun_prop)

theorem w560048 (F : ℝ → ℝ) (t u : ℝ) : ‖(F u : ℂ) * cexp (t * u * I)‖ = |F u| := by
  rw [norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem w435281 {T : ℝ} {F H : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 T)
    (hH : IntervalIntegrable H volume 0 T) (t : ℝ) :
    w857576 T (F + H) t = w857576 T F t + w857576 T H t := by
  unfold w857576
  rw [← intervalIntegral.integral_add (w036244 hF t)
    (w036244 hH t)]
  congr 1
  funext u
  simp only [Pi.add_apply, ofReal_add, add_mul]

theorem w190926 {T : ℝ} {F : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 T) :
    Continuous (w857576 T F) := by
  show Continuous fun t : ℝ => ∫ u in (0 : ℝ)..T, (F u : ℂ) * cexp (t * u * I)
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun u => |F u|) ?_ ?_
    hF.abs ?_
  · intro t
    exact (w036244 hF t).def'.aestronglyMeasurable
  · intro t
    exact ae_of_all _ fun u _ => (w560048 F t u).le
  · exact ae_of_all _ fun u _ => by fun_prop

theorem w268843 {T : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) : Continuous (w075430 T F) := by
  show Continuous fun t => ∑ τ : G, ‖w857576 T (F τ) t‖ ^ 2
  exact continuous_finset_sum _ fun τ _ => ((w190926 (hF τ)).norm.pow 2)

theorem w671531 {T : ℝ} {P Q : G → ℝ → ℝ}
    (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T) (hQ : ∀ τ, IntervalIntegrable (Q τ) volume 0 T)
    (t : ℝ) : w075430 T (P + Q) t ≤ 2 * w075430 T P t + 2 * w075430 T Q t := by
  unfold w075430
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  have e : w857576 T ((P + Q) τ) t = w857576 T (P τ) t + w857576 T (Q τ) t :=
    w435281 (hP τ) (hQ τ) t
  rw [e]
  have h1 := norm_add_le (w857576 T (P τ) t) (w857576 T (Q τ) t)
  have h2 := norm_nonneg (w857576 T (P τ) t + w857576 T (Q τ) t)
  have h3 := mul_le_mul h1 h1 h2 (by positivity)
  nlinarith [sq_nonneg (‖w857576 T (P τ) t‖ - ‖w857576 T (Q τ) t‖)]

theorem w930009 (a f h : G → ℂ) :
    ‖∑ σ : G, a σ * ∑ τ : G, f (σ * τ) * starRingEnd ℂ (h τ)‖ ≤
      (∑ σ : G, ‖a σ‖) * (√(∑ τ : G, ‖f τ‖ ^ 2) * √(∑ τ : G, ‖h τ‖ ^ 2)) := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hs := Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => ‖f τ‖ ^ 2)
  simp only [Equiv.coe_mulLeft] at hs
  calc ‖∑ τ : G, f (σ * τ) * starRingEnd ℂ (h τ)‖ ≤ ∑ τ : G, ‖f (σ * τ)‖ * ‖h τ‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp [norm_mul]
    _ ≤ √(∑ τ : G, ‖f (σ * τ)‖ ^ 2) * √(∑ τ : G, ‖h τ‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = √(∑ τ : G, ‖f τ‖ ^ 2) * √(∑ τ : G, ‖h τ‖ ^ 2) := by rw [hs]

theorem w315653 (D : v478720 sh) (k : D.idx) (δ : ℝ) : Measurable (D.v668546 k δ) := by
  have h : Measurable (logDeriv (D.fn k)) :=
    (measurable_deriv (D.fn k)).div (D.w112260 k).continuous.measurable
  show Measurable fun t : ℝ => (logDeriv (D.fn k) (1 / 2 + δ + t * I)).re
  exact Complex.measurable_re.comp (h.comp (by fun_prop))

theorem w354417 (D : v478720 sh) {T : ℝ} (k : D.idx) {F H : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hH : ∀ τ, IntervalIntegrable (H τ) volume 0 T) :
    Continuous (D.v137121 T k F H) := by
  show Continuous fun t => ∑ σ : G, D.coef σ k *
    ∑ τ : G, w857576 T (F (σ * τ)) t * starRingEnd ℂ (w857576 T (H τ) t)
  exact continuous_finset_sum _ fun σ _ => continuous_const.mul
    (continuous_finset_sum _ fun τ _ =>
      (w190926 (hF _)).mul (Complex.continuous_conj.comp (w190926 (hH τ))))

theorem w101077 (D : v478720 sh) (T : ℝ) (k : D.idx) (F H : G → ℝ → ℝ) (t : ℝ) :
    ‖D.v137121 T k F H t‖ ≤
      (∑ σ : G, ‖D.coef σ k‖) * (√(w075430 T F t) * √(w075430 T H t)) :=
  w930009 (fun σ => D.coef σ k) (fun τ => w857576 T (F τ) t)
    (fun τ => w857576 T (H τ) t)

theorem w161916 (D : v478720 sh) {T : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (t : ℝ) :
    D.v137121 T k (F + P) (F + P) t - D.v137121 T k F F t =
      D.v137121 T k F P t + D.v137121 T k P F t + D.v137121 T k P P t := by
  have e : ∀ τ, w857576 T ((F + P) τ) t = w857576 T (F τ) t + w857576 T (P τ) t :=
    fun τ => w435281 (hF τ) (hP τ) t
  simp only [v478720.v137121, e, map_add, add_mul, mul_add, Finset.sum_add_distrib]
  ring

theorem w789757 (D : v478720 sh) (k : D.idx) (δ : ℝ) {T : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) :
    Measurable fun t => |D.v668546 k δ t| * w075430 T F t :=
  (continuous_abs.measurable.comp (w315653 D k δ)).mul (w268843 hF).measurable

theorem w113549 (D : v478720 sh) {T δ : ℝ} {F : G → ℝ → ℝ}
    (h : D.w172219 T δ F ≠ ⊤) (k : D.idx) :
    ∫⁻ t, ENNReal.ofReal (|D.v668546 k δ t| * w075430 T F t) ≠ ⊤ := by
  intro hk
  apply h
  exact ENNReal.sum_eq_top.2 ⟨k, Finset.mem_univ _, hk⟩

theorem w810537 (D : v478720 sh) {T δ : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (h : D.w172219 T δ F ≠ ⊤) (k : D.idx) :
    Integrable fun t => |D.v668546 k δ t| * w075430 T F t :=
  ⟨(w789757 D k δ hF).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun t => mul_nonneg (abs_nonneg _) (w993331 _ _ _))).2
      (lt_top_iff_ne_top.2 (w113549 D h k))⟩

theorem w665229 (D : v478720 sh) {T δ : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (h : D.w172219 T δ F ≠ ⊤) :
    (D.w172219 T δ F).toReal = ∑ k, ∫ t, |D.v668546 k δ t| * w075430 T F t := by
  show (∑ k, ∫⁻ t, ENNReal.ofReal (|D.v668546 k δ t| * w075430 T F t)).toReal = _
  rw [ENNReal.toReal_sum fun k _ => w113549 D h k]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun t => mul_nonneg (abs_nonneg _) (w993331 _ _ _))
    (w789757 D k δ hF).aestronglyMeasurable).symm

theorem w445500 (D : v478720 sh) {T δ : ℝ} (k : D.idx) {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (h : D.w172219 T δ F ≠ ⊤) :
    Integrable fun t => D.v668546 k δ t * (D.v137121 T k F F t).re := by
  refine Integrable.mono' ((w810537 D hF h k).const_mul (∑ σ : G, ‖D.coef σ k‖)) ?_
    (ae_of_all _ fun t => ?_)
  · exact ((w315653 D k δ).mul
      (Complex.measurable_re.comp (w354417 D k hF hF).measurable)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    have h1 := w101077 D T k F F t
    rw [Real.mul_self_sqrt (w993331 _ _ _)] at h1
    calc |D.v668546 k δ t| * |(D.v137121 T k F F t).re|
        ≤ |D.v668546 k δ t| * ((∑ σ : G, ‖D.coef σ k‖) * w075430 T F t) :=
          mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans h1) (abs_nonneg _)
      _ = (∑ σ : G, ‖D.coef σ k‖) * (|D.v668546 k δ t| * w075430 T F t) := by ring

theorem w509535 (D : v478720 sh) {T δ : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (w483802 : D.w172219 T δ F ≠ ⊤) (w323015 : D.w172219 T δ P ≠ ⊤) :
    Integrable fun t => |D.v668546 k δ t| * (√(w075430 T F t) * √(w075430 T P t)) := by
  refine Integrable.mono' ((w810537 D hF w483802 k).add (w810537 D hP w323015 k)) ?_
    (ae_of_all _ fun t => ?_)
  · exact ((continuous_abs.measurable.comp (w315653 D k δ)).mul
      ((w268843 hF).sqrt.mul (w268843 hP).sqrt).measurable).aestronglyMeasurable
  · show ‖|D.v668546 k δ t| * (√(w075430 T F t) * √(w075430 T P t))‖ ≤
      |D.v668546 k δ t| * w075430 T F t + |D.v668546 k δ t| * w075430 T P t
    have a := Real.sqrt_nonneg (w075430 T F t)
    have b := Real.sqrt_nonneg (w075430 T P t)
    have ha := Real.mul_self_sqrt (w993331 T F t)
    have hb := Real.mul_self_sqrt (w993331 T P t)
    have hw := abs_nonneg (D.v668546 k δ t)
    rw [Real.norm_of_nonneg (by positivity)]
    have hab : √(w075430 T F t) * √(w075430 T P t) ≤ w075430 T F t + w075430 T P t := by
      nlinarith [sq_nonneg (√(w075430 T F t) - √(w075430 T P t))]
    nlinarith [mul_le_mul_of_nonneg_left hab hw]

theorem v185097 (D : v478720 sh) {T δ : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (t : ℝ) :
    ‖D.v668546 k δ t * (D.v137121 T k (F + P) (F + P) t).re -
        D.v668546 k δ t * (D.v137121 T k F F t).re‖ ≤
      (∑ σ : G, ‖D.coef σ k‖) * (2 * (|D.v668546 k δ t| * (√(w075430 T F t) * √(w075430 T P t))) +
        |D.v668546 k δ t| * w075430 T P t) := by
  rw [← mul_sub, ← Complex.sub_re, w161916 D k hF hP t, Real.norm_eq_abs, abs_mul]
  have h1 := w101077 D T k F P t
  have h2 := w101077 D T k P F t
  have h3 := w101077 D T k P P t
  have w717890 : √(w075430 T P t) * √(w075430 T P t) = w075430 T P t :=
    Real.mul_self_sqrt (w993331 _ _ _)
  have w795422 : |(D.v137121 T k F P t + D.v137121 T k P F t + D.v137121 T k P P t).re| ≤
      ‖D.v137121 T k F P t‖ + ‖D.v137121 T k P F t‖ + ‖D.v137121 T k P P t‖ :=
    (abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
  calc _ ≤ |D.v668546 k δ t| *
        ((∑ σ : G, ‖D.coef σ k‖) * (√(w075430 T F t) * √(w075430 T P t)) +
          (∑ σ : G, ‖D.coef σ k‖) * (√(w075430 T P t) * √(w075430 T F t)) +
          (∑ σ : G, ‖D.coef σ k‖) * (√(w075430 T P t) * √(w075430 T P t))) :=
        mul_le_mul_of_nonneg_left (w795422.trans (add_le_add (add_le_add h1 h2) h3)) (abs_nonneg _)
    _ = _ := by rw [w717890]; ring

theorem w170329 (D : v478720 sh) {T δ : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (w483802 : D.w172219 T δ F ≠ ⊤) (w323015 : D.w172219 T δ P ≠ ⊤) :
    ∫ t, |D.v668546 k δ t| * (√(w075430 T F t) * √(w075430 T P t)) ≤
      √(∫ t, |D.v668546 k δ t| * w075430 T F t) * √(∫ t, |D.v668546 k δ t| * w075430 T P t) := by
  have w824006 : ∀ t, 0 ≤ |D.v668546 k δ t| * w075430 T F t :=
    fun t => mul_nonneg (abs_nonneg _) (w993331 _ _ _)
  have w716020 : ∀ t, 0 ≤ |D.v668546 k δ t| * w075430 T P t :=
    fun t => mul_nonneg (abs_nonneg _) (w993331 _ _ _)
  have hfg : ∀ t, |D.v668546 k δ t| * (√(w075430 T F t) * √(w075430 T P t)) =
      √(|D.v668546 k δ t| * w075430 T F t) * √(|D.v668546 k δ t| * w075430 T P t) := by
    intro t
    rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_mul (abs_nonneg _)]
    calc |D.v668546 k δ t| * (√(w075430 T F t) * √(w075430 T P t))
        = (√|D.v668546 k δ t| * √|D.v668546 k δ t|) * (√(w075430 T F t) * √(w075430 T P t)) := by
          rw [Real.mul_self_sqrt (abs_nonneg _)]
      _ = _ := by ring
  have mF : MemLp (fun t => √(|D.v668546 k δ t| * w075430 T F t)) (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq
      (w789757 D k δ hF).sqrt.aestronglyMeasurable]
    exact (w810537 D hF w483802 k).congr (ae_of_all _ fun t => (Real.sq_sqrt (w824006 t)).symm)
  have w717005 : MemLp (fun t => √(|D.v668546 k δ t| * w075430 T P t)) (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq
      (w789757 D k δ hP).sqrt.aestronglyMeasurable]
    exact (w810537 D hP w323015 k).congr (ae_of_all _ fun t => (Real.sq_sqrt (w716020 t)).symm)
  have e1 : ∫ t, √(|D.v668546 k δ t| * w075430 T F t) ^ (2 : ℝ) =
      ∫ t, |D.v668546 k δ t| * w075430 T F t :=
    integral_congr_ae (ae_of_all _ fun t => by beta_reduce; rw [Real.rpow_two, Real.sq_sqrt (w824006 t)])
  have e2 : ∫ t, √(|D.v668546 k δ t| * w075430 T P t) ^ (2 : ℝ) =
      ∫ t, |D.v668546 k δ t| * w075430 T P t :=
    integral_congr_ae (ae_of_all _ fun t => by beta_reduce; rw [Real.rpow_two, Real.sq_sqrt (w716020 t)])
  calc ∫ t, |D.v668546 k δ t| * (√(w075430 T F t) * √(w075430 T P t))
      = ∫ t, √(|D.v668546 k δ t| * w075430 T F t) * √(|D.v668546 k δ t| * w075430 T P t) :=
        integral_congr_ae (ae_of_all _ hfg)
    _ ≤ (∫ t, √(|D.v668546 k δ t| * w075430 T F t) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∫ t, √(|D.v668546 k δ t| * w075430 T P t) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
          (ae_of_all _ fun t => Real.sqrt_nonneg _) (ae_of_all _ fun t => Real.sqrt_nonneg _) mF w717005
    _ = _ := by rw [e1, e2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]

end w777974

open w777974 in
theorem v478720.w454395 (D : v478720 sh) {T δ : ℝ} {P Q : G → ℝ → ℝ}
    (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T) (hQ : ∀ τ, IntervalIntegrable (Q τ) volume 0 T) :
    D.w172219 T δ (P + Q) ≤ 2 * D.w172219 T δ P + 2 * D.w172219 T δ Q := by
  have key : ∀ k, ∫⁻ t, ENNReal.ofReal (|D.v668546 k δ t| * w075430 T (P + Q) t) ≤
      2 * (∫⁻ t, ENNReal.ofReal (|D.v668546 k δ t| * w075430 T P t)) +
        2 * ∫⁻ t, ENNReal.ofReal (|D.v668546 k δ t| * w075430 T Q t) := by
    intro k
    rw [← lintegral_const_mul _ (w789757 D k δ hP).ennreal_ofReal,
      ← lintegral_const_mul _ (w789757 D k δ hQ).ennreal_ofReal,
      ← lintegral_add_left ((w789757 D k δ hP).ennreal_ofReal.const_mul _)]
    refine lintegral_mono fun t => ?_
    have hy : 0 ≤ |D.v668546 k δ t| * w075430 T P t := mul_nonneg (abs_nonneg _) (w993331 _ _ _)
    have hz : 0 ≤ |D.v668546 k δ t| * w075430 T Q t := mul_nonneg (abs_nonneg _) (w993331 _ _ _)
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    have hle := mul_le_mul_of_nonneg_left (w671531 hP hQ t) (abs_nonneg (D.v668546 k δ t))
    calc ENNReal.ofReal (|D.v668546 k δ t| * w075430 T (P + Q) t)
        ≤ ENNReal.ofReal (2 * (|D.v668546 k δ t| * w075430 T P t) +
            2 * (|D.v668546 k δ t| * w075430 T Q t)) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = _ := by
        rw [ENNReal.ofReal_add (mul_nonneg h2 hy) (mul_nonneg h2 hz), ENNReal.ofReal_mul h2,
          ENNReal.ofReal_mul h2, ENNReal.ofReal_ofNat]
  calc D.w172219 T δ (P + Q)
      = ∑ k, ∫⁻ t, ENNReal.ofReal (|D.v668546 k δ t| * w075430 T (P + Q) t) := rfl
    _ ≤ ∑ k, (2 * (∫⁻ t, ENNReal.ofReal (|D.v668546 k δ t| * w075430 T P t)) +
          2 * ∫⁻ t, ENNReal.ofReal (|D.v668546 k δ t| * w075430 T Q t)) :=
        Finset.sum_le_sum fun k _ => key k
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl

open w777974 in
theorem v478720.w689551 (D : v478720 sh) {T δ : ℝ} (hδ : 0 < δ) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (w483802 : D.w172219 T δ F ≠ ⊤) (w323015 : D.w172219 T δ P ≠ ⊤) :
    |D.w874905 T δ (F + P) - D.w874905 T δ F| ≤
      D.w502354 * (2 * √((D.w172219 T δ F).toReal * (D.w172219 T δ P).toReal) +
        (D.w172219 T δ P).toReal) := by
  have w190408 : ∀ τ, IntervalIntegrable ((F + P) τ) volume 0 T := fun τ => (hF τ).add (hP τ)
  have w201468 : D.w172219 T δ (F + P) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top w483802,
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top w323015⟩) (D.w454395 hF hP)
  have diff : D.w874905 T δ (F + P) - D.w874905 T δ F =
      ∑ k, ∫ t, (D.v668546 k δ t * (D.v137121 T k (F + P) (F + P) t).re -
        D.v668546 k δ t * (D.v137121 T k F F t).re) := by
    unfold v478720.w874905
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ =>
      (integral_sub (w445500 D k w190408 w201468) (w445500 D k hF w483802)).symm
  have nn : ∀ (H : G → ℝ → ℝ) k, 0 ≤ ∫ t, |D.v668546 k δ t| * w075430 T H t :=
    fun H k => integral_nonneg fun t => mul_nonneg (abs_nonneg _) (w993331 _ _ _)
  have w328156 : ∀ k, ∫ t, |D.v668546 k δ t| * w075430 T F t ≤ (D.w172219 T δ F).toReal := by
    intro k
    rw [w665229 D hF w483802]
    exact Finset.single_le_sum (f := fun k => ∫ t, |D.v668546 k δ t| * w075430 T F t)
      (fun k _ => nn F k) (Finset.mem_univ k)
  have w726972 : ∀ k, ∫ t, |D.v668546 k δ t| * w075430 T P t ≤ (D.w172219 T δ P).toReal := by
    intro k
    rw [w665229 D hP w323015]
    exact Finset.single_le_sum (f := fun k => ∫ t, |D.v668546 k δ t| * w075430 T P t)
      (fun k _ => nn P k) (Finset.mem_univ k)
  rw [diff, Real.sqrt_mul ENNReal.toReal_nonneg, v478720.w502354, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hA : 0 ≤ ∑ σ : G, ‖D.coef σ k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hc := w509535 D k hF hP w483802 w323015
  have hw := w810537 D hP w323015 k
  have hb : Integrable fun t => (∑ σ : G, ‖D.coef σ k‖) *
      (2 * (|D.v668546 k δ t| * (√(w075430 T F t) * √(w075430 T P t))) +
        |D.v668546 k δ t| * w075430 T P t) :=
    ((hc.const_mul 2).add hw).const_mul _
  calc |∫ t, (D.v668546 k δ t * (D.v137121 T k (F + P) (F + P) t).re -
        D.v668546 k δ t * (D.v137121 T k F F t).re)|
      ≤ ∫ t, (∑ σ : G, ‖D.coef σ k‖) *
          (2 * (|D.v668546 k δ t| * (√(w075430 T F t) * √(w075430 T P t))) +
            |D.v668546 k δ t| * w075430 T P t) := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le hb (ae_of_all _ fun t => v185097 D k hF hP t)
    _ = (∑ σ : G, ‖D.coef σ k‖) *
          (2 * (∫ t, |D.v668546 k δ t| * (√(w075430 T F t) * √(w075430 T P t))) +
            ∫ t, |D.v668546 k δ t| * w075430 T P t) := by
        rw [integral_const_mul, integral_add (hc.const_mul 2) hw, integral_const_mul]
    _ ≤ (∑ σ : G, ‖D.coef σ k‖) *
          (2 * (√(D.w172219 T δ F).toReal * √(D.w172219 T δ P).toReal) +
            (D.w172219 T δ P).toReal) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          (w726972 k)) hA
        exact (w170329 D k hF hP w483802 w323015).trans (mul_le_mul (Real.sqrt_le_sqrt (w328156 k))
          (Real.sqrt_le_sqrt (w726972 k)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end w920300
