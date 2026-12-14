import P.M00768
import P.M32680
import P.M17618

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194.w438592.w107505.w251752

open w439130.w772194 w439130.w772194.w438592.w107505.w216001
  w439130.w772194.w438592.w107505.w174926

variable {n : ℕ}

def w109079 (A : ℝ) (y : v506607 n) : ℝ := if w142498 y < 1 / 16 then A * w142498 y else if w142498 y < 1 then A else 0

theorem w584610 (y : v506607 n) : 0 ≤ w142498 y := Finset.sum_nonneg fun i _ => by positivity

theorem w970712 (y : v506607 n) : ‖y‖ ^ 2 ≤ w142498 y := by
  have h : ‖y‖ ≤ Real.sqrt (w142498 y) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  calc ‖y‖ ^ 2 ≤ Real.sqrt (w142498 y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = w142498 y := Real.sq_sqrt (w584610 y)

def w487843 (n : ℕ) (l A : ℝ) : ENNReal :=
  ENNReal.ofReal (4 / l * n * Real.exp (l / 4) * A) *
    ((∫⁻ y in ball (0 : v506607 n) 1, ENNReal.ofReal (w142498 y ^ (-((n : ℝ) - 1 / 2)))) +
      ENNReal.ofReal (16 ^ ((n : ℝ) + 1 / 2)) * volume (ball (0 : v506607 n) 1))


theorem w595884 {t : ℝ} (ht : 0 ≤ t) (ε : ℝ) :
    t * (t + ε ^ 2) ^ (-((n : ℝ) + 1 / 2)) ≤ t ^ (-((n : ℝ) - 1 / 2)) := by
  rcases ht.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact Real.rpow_nonneg le_rfl _
  · have h1 : (t + ε ^ 2) ^ (-((n : ℝ) + 1 / 2)) ≤ t ^ (-((n : ℝ) + 1 / 2)) :=
      Real.rpow_le_rpow_of_nonpos h (by nlinarith) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    calc t * (t + ε ^ 2) ^ (-((n : ℝ) + 1 / 2)) ≤ t * t ^ (-((n : ℝ) + 1 / 2)) :=
          mul_le_mul_of_nonneg_left h1 ht
      _ = t ^ (-((n : ℝ) - 1 / 2)) := by
          rw [show -((n : ℝ) - 1 / 2) = 1 + -((n : ℝ) + 1 / 2) by ring, Real.rpow_add h, Real.rpow_one]

theorem w515935 {l A ε : ℝ} (hl : 0 < l) (hA : 0 ≤ A) (hε : 0 < ε) {Ω : Set (v506607 n)}
    (w976298 : MeasurableSet Ω) {F v : v506607 n → ℝ}
    (hF : ∀ y ∈ Ω, F y * Real.exp (-v y) ≤ 4 / l * n * w109079 A y) :
    v296260 Ω F (fun y => v y - l / 4 * w142498 y + ((n : ℝ) + 1 / 2) * Real.log (w142498 y + ε ^ 2)) ≤
      w487843 n l A := by
  set k : ℝ := (n : ℝ) + 1 / 2
  set c₀ : ℝ := 4 / l * n * Real.exp (l / 4) * A
  have hc₀ : 0 ≤ c₀ := by positivity
  have w167635 : ∀ y ∈ Ω, ENNReal.ofReal (F y * Real.exp (-(v y - l / 4 * w142498 y + k * Real.log (w142498 y + ε ^ 2)))) ≤
      (ball (0 : v506607 n) 1).indicator
        (fun y => ENNReal.ofReal (c₀ * w142498 y ^ (-((n : ℝ) - 1 / 2))) + ENNReal.ofReal (c₀ * 16 ^ k)) y := by
    intro y hy
    have hN := w584610 y
    have hpos : 0 < w142498 y + ε ^ 2 := by positivity
    have hE : Real.exp (-(v y - l / 4 * w142498 y + k * Real.log (w142498 y + ε ^ 2))) =
        Real.exp (-v y) * (Real.exp (l / 4 * w142498 y) * (w142498 y + ε ^ 2) ^ (-k)) := by
      rw [Real.rpow_def_of_pos hpos, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hX : 0 ≤ Real.exp (l / 4 * w142498 y) * (w142498 y + ε ^ 2) ^ (-k) := by positivity
    have hFE : F y * Real.exp (-(v y - l / 4 * w142498 y + k * Real.log (w142498 y + ε ^ 2))) ≤
        4 / l * n * w109079 A y * (Real.exp (l / 4 * w142498 y) * (w142498 y + ε ^ 2) ^ (-k)) := by
      rw [hE, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hF y hy) hX
    by_cases h1 : w142498 y < 1
    · have hy1 : y ∈ ball (0 : v506607 n) 1 := by
        rw [mem_ball_zero_iff]
        nlinarith [w970712 y, norm_nonneg y]
      rw [indicator_of_mem hy1]
      have w354342 : Real.exp (l / 4 * w142498 y) ≤ Real.exp (l / 4) := Real.exp_le_exp.2 (by nlinarith)
      by_cases h2 : w142498 y < 1 / 16
      · refine le_add_right (ENNReal.ofReal_le_ofReal (hFE.trans ?_))
        simp only [w109079, h2, ↓reduceIte]
        have hm := w595884 (n := n) hN ε
        calc 4 / l * n * (A * w142498 y) * (Real.exp (l / 4 * w142498 y) * (w142498 y + ε ^ 2) ^ (-k))
            = 4 / l * n * A * Real.exp (l / 4 * w142498 y) * (w142498 y * (w142498 y + ε ^ 2) ^ (-k)) := by ring
          _ ≤ 4 / l * n * A * Real.exp (l / 4) * w142498 y ^ (-((n : ℝ) - 1 / 2)) := by gcongr
          _ = c₀ * w142498 y ^ (-((n : ℝ) - 1 / 2)) := by ring
      · refine le_add_left (ENNReal.ofReal_le_ofReal (hFE.trans ?_))
        simp only [w109079, h2, h1, ↓reduceIte]
        have w306891 : (w142498 y + ε ^ 2) ^ (-k) ≤ 16 ^ k := by
          calc (w142498 y + ε ^ 2) ^ (-k) ≤ (1 / 16 : ℝ) ^ (-k) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) (by nlinarith) (neg_nonpos.2 (by positivity))
            _ = 16 ^ k := by
                rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv]
        calc 4 / l * n * A * (Real.exp (l / 4 * w142498 y) * (w142498 y + ε ^ 2) ^ (-k))
            ≤ 4 / l * n * A * (Real.exp (l / 4) * 16 ^ k) := by gcongr
          _ = c₀ * 16 ^ k := by ring
    · have h0 : F y * Real.exp (-(v y - l / 4 * w142498 y + k * Real.log (w142498 y + ε ^ 2))) ≤ 0 := by
        refine hFE.trans (le_of_eq ?_)
        have h2 : ¬ w142498 y < 1 / 16 := fun h => h1 (h.trans (by norm_num))
        simp only [w109079, h1, h2, ↓reduceIte, mul_zero, zero_mul]
      rw [ENNReal.ofReal_of_nonpos h0]
      exact bot_le
  unfold v296260 w487843
  calc ∫⁻ y in Ω, ENNReal.ofReal (F y * Real.exp (-(v y - l / 4 * w142498 y + k * Real.log (w142498 y + ε ^ 2))))
      ≤ ∫⁻ y in Ω, (ball (0 : v506607 n) 1).indicator
        (fun y => ENNReal.ofReal (c₀ * w142498 y ^ (-((n : ℝ) - 1 / 2))) + ENNReal.ofReal (c₀ * 16 ^ k)) y :=
        setLIntegral_mono' w976298 w167635
    _ ≤ ∫⁻ y, (ball (0 : v506607 n) 1).indicator
        (fun y => ENNReal.ofReal (c₀ * w142498 y ^ (-((n : ℝ) - 1 / 2))) + ENNReal.ofReal (c₀ * 16 ^ k)) y :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ y in ball (0 : v506607 n) 1,
        (ENNReal.ofReal (c₀ * w142498 y ^ (-((n : ℝ) - 1 / 2))) + ENNReal.ofReal (c₀ * 16 ^ k)) :=
        lintegral_indicator measurableSet_ball _
    _ = ENNReal.ofReal c₀ * ((∫⁻ y in ball (0 : v506607 n) 1, ENNReal.ofReal (w142498 y ^ (-((n : ℝ) - 1 / 2)))) +
        ENNReal.ofReal (16 ^ k) * volume (ball (0 : v506607 n) 1)) := by
      rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      simp only [ENNReal.ofReal_mul hc₀]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      ring

theorem w792457 (hL : w566298) (hP : w743135) (w252477 : w487251) {l R A ε : ℝ}
    (hl : 0 < l) (hR : 0 < R) (hA : 0 ≤ A) (hε : 0 < ε) {v : v506607 n → ℝ}
    (w573381 : ContDiffOn ℝ ∞ v (ball 0 R)) (w052155 : ∀ y ∈ ball (0 : v506607 n) R, ∀ u, l * w142498 u ≤ w292380 v y u)
    {g : v506607 n → ℂ} (hg : ContDiffOn ℝ ∞ g (ball 0 R))
    (w375690 : ∀ y ∈ ball (0 : v506607 n) R, ∀ j, ‖w117638 g y (w984732 j)‖ ^ 2 * Real.exp (-v y) ≤ w109079 A y) :
    ∃ h : v506607 n → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧
      v296260 (ball 0 R) (fun y => ‖g y - h y‖ ^ 2)
        (fun y => v y - l / 4 * w142498 y + ((n : ℝ) + 1 / 2) * Real.log (w142498 y + ε ^ 2)) ≤
        2 * w487843 n l A := by
  set Ω : Set (v506607 n) := ball 0 R
  set k : ℝ := (n : ℝ) + 1 / 2
  set w : v506607 n → ℝ := fun y => v y + (-(l / 2)) * w142498 y + k * Real.log (w142498 y + ε ^ 2)
  set φ : v506607 n → ℝ := fun y => l / 4 * w142498 y
  set F : v506607 n → ℝ := fun y => 4 / l * ∑ j, ‖w117638 g y (w984732 j)‖ ^ 2
  have w448214 : IsOpen Ω := isOpen_ball
  have w846386 : ContDiff ℝ ∞ (fun y : v506607 n => Real.log (w142498 y + ε ^ 2)) :=
    w069511.add contDiff_const |>.log fun y => by have := w584610 y; positivity
  have hwc : ContDiffOn ℝ ∞ w Ω :=
    (w573381.add (contDiffOn_const.mul w069511.contDiffOn)).add (contDiffOn_const.mul w846386.contDiffOn)
  have hw : w735272 Ω w := by
    refine w323918 hP w448214 hwc fun y hy u => ?_
    have hvy : ContDiffAt ℝ 2 v y := (w573381.contDiffAt (w448214.mem_nhds hy)).of_le (by simp)
    have hn2 : ContDiffAt ℝ 2 (fun y : v506607 n => -(l / 2) * w142498 y) y :=
      contDiffAt_const.mul (w069511.contDiffAt.of_le (by simp))
    have w667311 : ContDiffAt ℝ 2 (fun y : v506607 n => k * Real.log (w142498 y + ε ^ 2)) y :=
      contDiffAt_const.mul (w846386.contDiffAt.of_le (by simp))
    have e1 := w931118 (f := fun y => v y + -(l / 2) * w142498 y) (hvy.add hn2) w667311 u
    have e2 := w931118 (f := v) hvy hn2 u
    have w694113 := w217549 ((w069511 (n := n)).contDiffAt (x := y) |>.of_le (by simp)) (-(l / 2)) u
    have w033666 := w217549 (w846386.contDiffAt (x := y) |>.of_le (by simp)) k u
    have w574061 := w255535 hL hε y u
    have w727708 := (hL.2.2.2 n y u).1
    have hk : 0 ≤ k := by positivity
    simp only [w]
    rw [show (fun y => v y + -(l / 2) * w142498 y + k * Real.log (w142498 y + ε ^ 2)) =
      (fun y => v y + -(l / 2) * w142498 y) + (fun y => k * Real.log (w142498 y + ε ^ 2)) from rfl, e1,
      show (fun y => v y + -(l / 2) * w142498 y) = v + (fun y => -(l / 2) * w142498 y) from rfl, e2, w694113, w033666, w727708]
    have := w052155 y hy u
    have hu := w584610 u
    nlinarith [mul_nonneg hk w574061]
  have hD : w557413 Ω g F φ := by
    refine ⟨hg, contDiffOn_const.mul w069511.contDiffOn, ?_, fun y hy => ⟨?_, fun u => ⟨?_, ?_⟩⟩⟩
    · have hfd := hg.continuousOn_fderiv_of_isOpen w448214 (by simp)
      refine continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => ?_)
      refine (ContinuousOn.norm ?_).pow 2
      unfold w117638
      refine ((hfd.clm_apply continuousOn_const).add
        (continuousOn_const.mul (hfd.clm_apply continuousOn_const))).div_const 2
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by positivity)
    · rw [w217549 ((w069511 (n := n)).contDiffAt.of_le (by simp)), (hL.2.2.2 n y u).1]
      exact mul_nonneg (by positivity) (w584610 u)
    · have hdiff : DifferentiableAt ℝ g y :=
        (hg.contDiffAt (w448214.mem_nhds hy)).differentiableAt (by simp)
      rw [w217549 ((w069511 (n := n)).contDiffAt.of_le (by simp)), (hL.2.2.2 n y u).1]
      have := w247228 hdiff u
      calc ‖w117638 g y u‖ ^ 2 ≤ (∑ j, ‖w117638 g y (w984732 j)‖ ^ 2) * w142498 u := this
        _ = F y * (l / 4 * w142498 u) := by simp only [F]; field_simp
  obtain ⟨h, hh, w749115⟩ := w252477 n Ω g F φ w (w439130.w772194.w438592.w107505.w365385.w346103 hL hR) hw hD
  refine ⟨h, hh, ?_⟩
  have w667744 : (w + φ) = fun y => v y - l / 4 * w142498 y + k * Real.log (w142498 y + ε ^ 2) := by
    funext y
    simp only [Pi.add_apply, w, φ]
    ring
  rw [← w667744]
  refine w749115.trans ?_
  gcongr
  rw [w667744]
  refine w515935 hl hA hε measurableSet_ball fun y hy => ?_
  calc F y * Real.exp (-v y) = 4 / l * ∑ j, ‖w117638 g y (w984732 j)‖ ^ 2 * Real.exp (-v y) := by
        simp only [F]
        rw [mul_assoc, Finset.sum_mul]
    _ ≤ 4 / l * ∑ _j : Fin n, w109079 A y := by
        gcongr with j
        exact w375690 y hy j
    _ = 4 / l * n * w109079 A y := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end w439130.w772194.w438592.w107505.w251752
