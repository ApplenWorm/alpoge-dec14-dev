import P.M71967

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194.w438592.w107505.w109088

open w439130.w772194 w439130.w772194.w438592.w107505.w251752
  w439130.w772194.w438592.w107505.w174926

variable {n : ℕ}

def w756706 (y : v506607 n) : ℝ := Real.smoothTransition (16 / 3 * (1 / 4 - w142498 y))

theorem w031833 : ContDiff ℝ ∞ (w756706 : v506607 n → ℝ) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub w069511))

theorem w273276 {y : v506607 n} (hy : w142498 y < 1 / 16) : w756706 y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem w890134 {y : v506607 n} (hy : 1 / 4 ≤ w142498 y) : w756706 y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

theorem w920694 (y : v506607 n) : 0 ≤ w756706 y ∧ w756706 y ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem w571004 {y : v506607 n} (hy : w142498 y < 1 / 16) : fderiv ℝ w756706 y = 0 := by
  have h : (w756706 : v506607 n → ℝ) =ᶠ[𝓝 y] fun _ => 1 := by
    have ho : IsOpen {z : v506607 n | w142498 z < 1 / 16} :=
      isOpen_lt (w069511 (n := n)).continuous continuous_const
    filter_upwards [ho.mem_nhds hy] with z hz using w273276 hz
  rw [h.fderiv_eq, fderiv_const_apply]

theorem w053443 : ∃ K, 0 ≤ K ∧ ∀ y : v506607 n, ‖fderiv ℝ w756706 y‖ ≤ K := by
  have hsupp : HasCompactSupport (w756706 : v506607 n → ℝ) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : v506607 n) 1) fun y hy => w890134 ?_
    have h1 : 1 < ‖y‖ := by simpa using hy
    nlinarith [w970712 y]
  obtain ⟨K, hK⟩ := (w031833.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hsupp.fderiv ℝ)
  exact ⟨max K 0, le_max_right _ _, fun y => (hK y).trans (le_max_left _ _)⟩

def w474631 (P : v506607 n → ℂ) (y : v506607 n) : ℂ := (w756706 y : ℂ) * cexp (1 / 2 * P y)

theorem w098601 (P : v506607 n → ℂ) {y : v506607 n} (hy : 1 / 4 < w142498 y) :
    w474631 P =ᶠ[𝓝 y] fun _ => 0 := by
  have ho : IsOpen {z : v506607 n | 1 / 4 < w142498 z} := isOpen_lt continuous_const (w069511 (n := n)).continuous
  filter_upwards [ho.mem_nhds hy] with z hz
  simp [w474631, w890134 hz.le]

theorem w682549 {y : v506607 n} (hy : w142498 y < 1) : y ∈ ball (0 : v506607 n) 1 := by
  rw [mem_ball_zero_iff]
  nlinarith [w970712 y, norm_nonneg y]

theorem w095982 {P : v506607 n → ℂ} (hP : ContDiffOn ℝ ∞ P (ball 0 1)) : ContDiff ℝ ∞ (w474631 P) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : w142498 y < 1
  · have w595624 : ContDiffAt ℝ ∞ P y := hP.contDiffAt (isOpen_ball.mem_nhds (w682549 hy))
    exact (ofRealCLM.contDiff.comp w031833).contDiffAt.mul
      ((contDiffAt_const.mul w595624).cexp)
  · exact contDiffAt_const.congr_of_eventuallyEq (w098601 P (by linarith))

theorem w736608 (j : Fin n) : ‖w984732 j‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  by_cases h : i = j
  · subst h; simp [w984732]
  · simp [w984732, h]

theorem w876444 (z : ℂ) : ‖cexp (1 / 2 * z)‖ ^ 2 = Real.exp z.re := by
  rw [Complex.norm_exp, sq, ← Real.exp_add]
  congr 1
  simp
  ring

theorem w614970 {P : v506607 n → ℂ} (hP : ContDiffOn ℝ ∞ P (ball 0 1)) {y : v506607 n}
    (hy : y ∈ ball (0 : v506607 n) 1) (u : v506607 n) :
    ‖w117638 (w474631 P) y u‖ ≤ ‖cexp (1 / 2 * P y)‖ * (‖w117638 P y u‖ / 2 + ‖fderiv ℝ w756706 y‖ * ‖u‖) := by
  have w513159 : HasFDerivAt P (fderiv ℝ P y) y :=
    ((hP.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hχ : HasFDerivAt (fun z => (w756706 z : ℂ)) (ofRealCLM.comp (fderiv ℝ w756706 y)) y :=
    ofRealCLM.hasFDerivAt.comp y ((w031833.differentiable (by simp)) y).hasFDerivAt
  have hE := (w513159.const_mul (1 / 2 : ℂ)).cexp
  have hg : HasFDerivAt (fun z => (w756706 z : ℂ) * cexp (1 / 2 * P z)) _ y := hχ.mul hE
  set D := fderiv ℝ w756706 y
  have key : w117638 (w474631 P) y u = cexp (1 / 2 * P y) * ((w756706 y : ℂ) / 2 * w117638 P y u +
      (((D u : ℝ) : ℂ) + I * ((D (I • u) : ℝ) : ℂ)) / 2) := by
    unfold w117638
    rw [show w474631 P = fun z => (w756706 z : ℂ) * cexp (1 / 2 * P z) from rfl, hg.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ofRealCLM_apply, smul_eq_mul]
    ring
  rw [key, norm_mul]
  gcongr
  have h1 : ‖(w756706 y : ℂ) / 2 * w117638 P y u‖ ≤ ‖w117638 P y u‖ / 2 := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (w920694 y).1]
    have := (w920694 y).2
    have := norm_nonneg (w117638 P y u)
    simp only [RCLike.norm_ofNat]
    nlinarith
  have ha : ‖((D u : ℝ) : ℂ)‖ ≤ ‖D‖ * ‖u‖ := by
    rw [Complex.norm_real]; exact D.le_opNorm u
  have hb : ‖((D (I • u) : ℝ) : ℂ)‖ ≤ ‖D‖ * ‖u‖ := by
    rw [Complex.norm_real]
    calc ‖D (I • u)‖ ≤ ‖D‖ * ‖I • u‖ := D.le_opNorm _
      _ = ‖D‖ * ‖u‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h2 : ‖(((D u : ℝ) : ℂ) + I * ((D (I • u) : ℝ) : ℂ)) / 2‖ ≤ ‖D‖ * ‖u‖ := by
    rw [norm_div]
    simp only [RCLike.norm_ofNat]
    have := norm_add_le ((D u : ℝ) : ℂ) (I * ((D (I • u) : ℝ) : ℂ))
    rw [norm_mul, Complex.norm_I, one_mul] at this
    linarith
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem w799848 {P : v506607 n → ℂ} {v : v506607 n → ℝ} {c K : ℝ} (hP : ContDiffOn ℝ ∞ P (ball 0 1))
    (hc : 0 ≤ c) (hK0 : 0 ≤ K) (hK : ∀ y, ‖fderiv ℝ (w756706 : v506607 n → ℝ) y‖ ≤ K)
    (w403388 : ∀ y ∈ ball (0 : v506607 n) 1, |(P y).re - v y| ≤ c * ‖y‖ ^ 2 ∧ ∀ u, ‖w117638 P y u‖ ≤ c * ‖y‖ * ‖u‖) :
    (∀ y j, ‖w117638 (w474631 P) y (w984732 j)‖ ^ 2 * Real.exp (-v y) ≤ w109079 (Real.exp c * (c / 2 + K) ^ 2) y) ∧
    (∀ y, ‖w474631 P y‖ ^ 2 * Real.exp (-v y) ≤ Real.exp c) ∧ (∀ y, 1 / 4 ≤ w142498 y → w474631 P y = 0) ∧
    ‖w474631 P 0‖ ^ 2 * Real.exp (-v 0) = 1 := by
  have hE : ∀ y ∈ ball (0 : v506607 n) 1, ‖cexp (1 / 2 * P y)‖ ^ 2 * Real.exp (-v y) ≤ Real.exp (c * ‖y‖ ^ 2) := by
    intro y hy
    rw [w876444, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (w403388 y hy).1).2])
  have hy1 : ∀ y ∈ ball (0 : v506607 n) 1, ‖y‖ ^ 2 ≤ 1 := fun y hy => by
    have := mem_ball_zero_iff.1 hy
    nlinarith [norm_nonneg y]
  refine ⟨fun y j => ?_, fun y => ?_, fun y hy => by simp [w474631, w890134 hy], ?_⟩
  · by_cases h1 : w142498 y < 1
    · have hy := w682549 h1
      have hd := w614970 hP hy (w984732 j)
      have hdP := (w403388 y hy).2 (w984732 j)
      have hax := w736608 j
      have hny := norm_nonneg y
      have w319989 : ‖w117638 P y (w984732 j)‖ / 2 + ‖fderiv ℝ w756706 y‖ * ‖w984732 j‖ ≤ c * ‖y‖ / 2 + ‖fderiv ℝ w756706 y‖ := by
        have := norm_nonneg (fderiv ℝ (w756706 : v506607 n → ℝ) y)
        have : c * ‖y‖ * ‖w984732 j‖ ≤ c * ‖y‖ := mul_le_of_le_one_right (by positivity) hax
        nlinarith [norm_nonneg (w984732 j)]
      have hsq : ‖w117638 (w474631 P) y (w984732 j)‖ ^ 2 ≤
          ‖cexp (1 / 2 * P y)‖ ^ 2 * (c * ‖y‖ / 2 + ‖fderiv ℝ w756706 y‖) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hd.trans (mul_le_mul_of_nonneg_left w319989 (norm_nonneg _))) 2
      have w354342 : Real.exp (c * ‖y‖ ^ 2) ≤ Real.exp c := Real.exp_le_exp.2 (by nlinarith [hy1 y hy])
      have w137697 : ‖w117638 (w474631 P) y (w984732 j)‖ ^ 2 * Real.exp (-v y) ≤
          Real.exp c * (c * ‖y‖ / 2 + ‖fderiv ℝ w756706 y‖) ^ 2 := by
        calc ‖w117638 (w474631 P) y (w984732 j)‖ ^ 2 * Real.exp (-v y)
            ≤ ‖cexp (1 / 2 * P y)‖ ^ 2 * (c * ‖y‖ / 2 + ‖fderiv ℝ w756706 y‖) ^ 2 * Real.exp (-v y) :=
              mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
          _ = (‖cexp (1 / 2 * P y)‖ ^ 2 * Real.exp (-v y)) * (c * ‖y‖ / 2 + ‖fderiv ℝ w756706 y‖) ^ 2 := by ring
          _ ≤ Real.exp c * (c * ‖y‖ / 2 + ‖fderiv ℝ w756706 y‖) ^ 2 :=
              mul_le_mul_of_nonneg_right ((hE y hy).trans w354342) (sq_nonneg _)
      by_cases h2 : w142498 y < 1 / 16
      · simp only [w109079, h2, ↓reduceIte]
        rw [w571004 h2, norm_zero, add_zero] at w137697
        refine w137697.trans ?_
        have hn := w970712 y
        have : (c * ‖y‖ / 2) ^ 2 ≤ (c / 2 + K) ^ 2 * w142498 y := by
          have : (c * ‖y‖ / 2) ^ 2 = (c / 2) ^ 2 * ‖y‖ ^ 2 := by ring
          rw [this]
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2) hn (by positivity) (by positivity)
        calc Real.exp c * (c * ‖y‖ / 2) ^ 2 ≤ Real.exp c * ((c / 2 + K) ^ 2 * w142498 y) := by gcongr
          _ = Real.exp c * (c / 2 + K) ^ 2 * w142498 y := by ring
      · simp only [w109079, h2, h1, ↓reduceIte]
        refine w137697.trans ?_
        have hy' : ‖y‖ ≤ 1 := (mem_ball_zero_iff.1 hy).le
        have : c * ‖y‖ / 2 + ‖fderiv ℝ w756706 y‖ ≤ c / 2 + K := by
          have := hK y
          nlinarith
        gcongr
    · have h2 : ¬ w142498 y < 1 / 16 := fun h => h1 (h.trans (by norm_num))
      have hz : fderiv ℝ (w474631 P) y = 0 := by
        rw [(w098601 P (by linarith : (1 : ℝ) / 4 < w142498 y)).fderiv_eq, fderiv_const_apply]
      simp only [w109079, h1, h2, ↓reduceIte, w117638, hz]
      simp
  · by_cases h1 : w142498 y < 1
    · have hy := w682549 h1
      have : ‖w474631 P y‖ ^ 2 ≤ ‖cexp (1 / 2 * P y)‖ ^ 2 := by
        rw [w474631, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (w920694 y).1]
        have := (w920694 y)
        rw [mul_pow]
        exact mul_le_of_le_one_left (by positivity) (by nlinarith)
      calc ‖w474631 P y‖ ^ 2 * Real.exp (-v y) ≤ ‖cexp (1 / 2 * P y)‖ ^ 2 * Real.exp (-v y) :=
            mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
        _ ≤ Real.exp (c * ‖y‖ ^ 2) := hE y hy
        _ ≤ Real.exp c := Real.exp_le_exp.2 (by nlinarith [hy1 y hy])
    · rw [show w474631 P y = 0 by simp [w474631, w890134 (by linarith : (1 : ℝ) / 4 ≤ w142498 y)]]
      simp [Real.exp_nonneg]
  · have h0 : w142498 (0 : v506607 n) = 0 := by simp [w142498]
    have hc0 := w273276 (n := n) (y :=           0) (by rw [h0]; norm_num)
    have w795422 : (P 0).re = v 0 := by
      have := (w403388 0 (mem_ball_self one_pos)).1
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
      linarith [abs_nonneg ((P 0).re - v 0),     abs_le.1 this]
    rw [w474631, hc0, Complex.ofReal_one, one_mul, w876444, w795422, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero]

end w439130.w772194.w438592.w107505.w109088
