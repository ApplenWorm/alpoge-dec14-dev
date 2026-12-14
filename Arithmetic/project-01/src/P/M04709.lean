import P.M37608

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194.w688134

variable {N : ℕ}

private lemma w310372 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (h : f =ᶠ[𝓝 y] g) (v : E) : w292380 f y v = w292380 g y v := by
  unfold w292380
  rw [h.fderiv.fderiv_eq]

private lemma w134422 {ψ : v506607 N → ℝ} (hψ : v935088 ψ) {y : v506607 N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 ψ y :=
  (hψ.1.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)

private lemma w547087 (hL : w566298) {ψ : v506607 N → ℝ} (hψ : v935088 ψ) {y : v506607 N} (hy : y ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (V : v506607 N) : w292380 ψ (c • y) (c • V) = w292380 ψ y V := by
  set L : v506607 N →L[ℂ] v506607 N := c • ContinuousLinearMap.id ℂ (v506607 N) with w842274
  have w917961 : ∀ z, L z = c • z := fun z => by simp [w842274]
  have hcomp : ψ ∘ L = ψ := funext fun z => by simp [w917961, hψ.2 c z hc]
  have key := hL.2.1 (v506607 N) (v506607 N) ψ L y V (by rw [w917961]; exact w134422 hψ (smul_ne_zero hc hy))
    (L.analyticAt y)
  rw [hcomp, L.fderiv, w917961, w917961] at key
  exact key.symm

private lemma w238472 (hL : w566298) {ψ : v506607 N → ℝ} (hψ : v935088 ψ) {y : v506607 N}
    (hy : y ≠ 0) (a : ℂ) (V : v506607 N) : w292380 ψ y (a • y + V) = w292380 ψ y V := by
  set Φ : ℂ × ℂ → v506607 N := fun q => (1 + q.1) • y + ((1 + q.1) * q.2) • V with hΦ
  set P : ℂ × ℂ → v506607 N := fun q => y + q.2 • V with hP
  have w469143 : HasFDerivAt Φ ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight y +
      ((1 + (0 : ℂ × ℂ).1) • ContinuousLinearMap.snd ℂ ℂ ℂ +
        (0 : ℂ × ℂ).2 • ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight V) (0 : ℂ × ℂ) := by
    have h1 : HasFDerivAt (fun q : ℂ × ℂ => 1 + q.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) (0 : ℂ × ℂ) :=
      (hasFDerivAt_fst).const_add 1
    exact (h1.smul_const y).add ((h1.mul hasFDerivAt_snd).smul_const V)
  have w513159 : HasFDerivAt P ((ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight V) (0 : ℂ × ℂ) :=
    (hasFDerivAt_snd.smul_const V).const_add y
  have hu : AnalyticAt ℂ (fun q : ℂ × ℂ => 1 + q.1) 0 := analyticAt_const.add analyticAt_fst
  have w064575 : AnalyticAt ℂ Φ 0 :=
    (hu.smul analyticAt_const).add ((hu.mul analyticAt_snd).smul analyticAt_const)
  have hPa : AnalyticAt ℂ P 0 := analyticAt_const.add (analyticAt_snd.smul analyticAt_const)
  have w120671 : Φ 0 = y := by simp [hΦ]
  have hP0 : P 0 = y := by simp [hP]
  have e1 := hL.2.1 (ℂ × ℂ) (v506607 N) ψ Φ 0 (a, 1) (by rw [w120671]; exact w134422 hψ hy) w064575
  have e2 := hL.2.1 (ℂ × ℂ) (v506607 N) ψ P 0 (a, 1) (by rw [hP0]; exact w134422 hψ hy) hPa
  rw [w469143.fderiv, w120671] at e1
  rw [w513159.fderiv, hP0] at e2
  have w000881 : ψ ∘ Φ =ᶠ[𝓝 0] ψ ∘ P := by
    have w713276 : ∀ᶠ q : ℂ × ℂ in 𝓝 0, 1 + q.1 ≠ 0 :=
      (continuous_const.add continuous_fst).continuousAt.eventually_ne (by simp)
    filter_upwards [w713276] with q hq
    have : Φ q = (1 + q.1) • P q := by
      simp only [hΦ, hP, smul_add, mul_smul]
    simp only [Function.comp, this, hψ.2 _ _ hq]
  have w694113 := w310372 w000881 (a, 1)
  simp at e1 e2
  rw [← e1, ← e2, w694113]

private lemma w970712 (V : v506607 N) : ‖V‖ ^ 2 ≤ w142498 V := by
  have h0 : 0 ≤ w142498 V := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hle : ‖V‖ ≤ Real.sqrt (w142498 V) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖V j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  calc ‖V‖ ^ 2 ≤ Real.sqrt (w142498 V) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = w142498 V := Real.sq_sqrt h0

private lemma w124187 (c : ℂ) (y : v506607 N) : w142498 (c • y) = ‖c‖ ^ 2 * w142498 y := by
  simp only [w142498, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma w347016 (y : v506607 N) : star y ⬝ᵥ y = (w142498 y : ℂ) := by
  simp only [dotProduct, w142498, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Complex.conj_mul' (y i)

private lemma w584023 {y : v506607 N} (hy : y ≠ 0) : 0 < w142498 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have : 0 < ‖y i‖ ^ 2 := by positivity
  exact lt_of_lt_of_le this
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem w289718 (hL : w566298) (hG : w915377) {N : ℕ} (ψ : v506607 N → ℝ)
    (hψ : v935088 ψ) : ∃ K : ℝ, ∀ y : v506607 N, y ≠ 0 → ∀ V, |w292380 ψ y V| ≤ K * w189011 y V := by
  set S : Set (v506607 N) := {y | w142498 y = 1} with w677583
  have w654061 : Continuous (fun y : v506607 N => w142498 y) := by
    unfold w142498; fun_prop
  have hS : IsCompact S := by
    refine isCompact_of_isClosed_isBounded (isClosed_eq w654061 continuous_const) ?_
    refine (isBounded_closedBall : Bornology.IsBounded (closedBall (0 : v506607 N) 1)).subset fun y hy => ?_
    rw [mem_closedBall, dist_zero_right]
    have h1 : ‖y‖ ^ 2 ≤ 1 := (w970712 y).trans (le_of_eq hy)
    nlinarith [norm_nonneg y]
  have hS0 : S ⊆ {0}ᶜ := fun y hy h0 => by
    simp only [mem_singleton_iff] at h0
    simp [w677583, h0, w142498] at hy
  have hcont : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ ψ) y) {0}ᶜ :=
    (hψ.1.fderiv_of_isOpen isOpen_compl_singleton (m := 1) (by simp)).continuousOn_fderiv_of_isOpen
      isOpen_compl_singleton (by simp)
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn (hcont.mono hS0)
  have w825584 : ∀ y ∈ S, ∀ W : v506607 N, |w292380 ψ y W| ≤ M / 2 * w142498 W := by
    intro y hy W
    set D := fderiv ℝ (fderiv ℝ ψ) y
    have w458667 : ‖(I • W : v506607 N)‖ = ‖W‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    have h1 : |D W W| ≤ ‖D‖ * ‖W‖ * ‖W‖ := by
      rw [← Real.norm_eq_abs]; exact D.le_opNorm₂ W W
    have h2 : |D (I • W) (I • W)| ≤ ‖D‖ * ‖W‖ * ‖W‖ := by
      rw [← Real.norm_eq_abs, ← w458667]; exact D.le_opNorm₂ _ _
    have hD : ‖D‖ ≤ M := hM y hy
    have hW := w970712 W
    have w052155 : w292380 ψ y W = (D W W + D (I • W) (I • W)) / 4 := rfl
    rw [w052155, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h3 : |D W W + D (I • W) (I • W)| ≤ 2 * (‖D‖ * ‖W‖ ^ 2) := by
      calc _ ≤ |D W W| + |D (I • W) (I • W)| := abs_add_le _ _
        _ ≤ _ := by nlinarith
    have h4 : ‖D‖ * ‖W‖ ^ 2 ≤ M * w142498 W := by
      have : 0 ≤ ‖D‖ := norm_nonneg _
      calc ‖D‖ * ‖W‖ ^ 2 ≤ ‖D‖ * w142498 W := mul_le_mul_of_nonneg_left hW this
        _ ≤ M * w142498 W := mul_le_mul_of_nonneg_right hD ((sq_nonneg _).trans hW)
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  have w991868 : ∀ y ∈ S, ∀ V : v506607 N, |w292380 ψ y V| ≤ M / 2 * w189011 y V := by
    intro y hy V
    have hy0 : y ≠ 0 := fun h => hS0 hy (by simp [h])
    set a := star y ⬝ᵥ V
    set W := V - a • y with hW
    have hVW : V = a • y + W := by rw [hW]; abel
    have w576170 : star y ⬝ᵥ W = 0 := by
      rw [hW, dotProduct_sub, dotProduct_smul, w347016, show w142498 y = 1 from hy]
      simp [a]
    have w687821 : w189011 y V = w142498 W := by
      have := (hG N 0).2 y hy0
      have e := (this.2 W).2.2.2 1 a one_ne_zero
      rw [one_smul, one_smul, add_comm] at e
      rw [hVW, e]
      simp only [w189011, w576170, norm_zero, show w142498 y = 1 from hy]
      ring
    rw [w687821, hVW, w238472 hL hψ hy0]
    exact w825584 y hy W
  refine ⟨M / 2, fun y hy V => ?_⟩
  have hp := w584023 hy
  set r := Real.sqrt (w142498 y)
  have hr : 0 < r := Real.sqrt_pos.2 hp
  set c : ℂ := ((r⁻¹ : ℝ) : ℂ)
  have hc : c ≠ 0 := by simp [c, hr.ne']
  have w924030 : c • y ∈ S := by
    show w142498 (c • y) = 1
    rw [w124187]
    simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_pow,
      Real.sq_sqrt hp.le, r]
    exact inv_mul_cancel₀ hp.ne'
  have e1 := w547087 hL hψ hy hc V
  have e2 := (((hG N 0).2 y hy).2 V).2.2.2 c 0 hc
  rw [zero_smul, add_zero] at e2
  rw [← e1, ← e2]
  exact w991868 _ w924030 _

end w439130.w772194.w688134
