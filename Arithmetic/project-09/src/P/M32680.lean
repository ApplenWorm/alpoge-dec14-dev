import P.M11240

noncomputable section
open Metric Set Filter Topology
open scoped ContDiff

namespace w439130.w772194.w438592.w107505.w365385
open w439130.w772194

private theorem w165605 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} (s : Finset ι)
    (f : ι → E → ℝ) {y : E} (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) y) (v : E) :
    w292380 (fun z => ∑ i ∈ s, f i z) y v = ∑ i ∈ s, w292380 (f i) y v := by
  have w000881 : ∀ᶠ z in 𝓝 y, ∀ i ∈ s, DifferentiableAt ℝ (f i) z := by
    rw [Filter.eventually_all_finset]
    intro i hi
    filter_upwards [(hf i hi).eventually (by simp)] with z hz
    exact hz.differentiableAt (by norm_num)
  have h1 : (fderiv ℝ (fun z => ∑ i ∈ s, f i z)) =ᶠ[𝓝 y] fun z => ∑ i ∈ s, fderiv ℝ (f i) z := by
    filter_upwards [w000881] with z hz
    exact fderiv_fun_sum hz
  have h2 : fderiv ℝ (fderiv ℝ (fun z => ∑ i ∈ s, f i z)) y = ∑ i ∈ s, fderiv ℝ (fderiv ℝ (f i)) y := by
    rw [h1.fderiv_eq]
    exact fderiv_fun_sum fun i hi => ((hf i hi).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  simp only [w292380, h2, FunLike.coe_sum, Finset.sum_apply]
  rw [← Finset.sum_div, Finset.sum_add_distrib]

private def v724479 {n : ℕ} (j : Fin n) : v506607 n →L[ℂ] v506607 1 :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj j

private theorem w935817 {n : ℕ} (j : Fin n) (y : v506607 n) : w142498 (v724479 j y) = ‖y j‖ ^ 2 := by
  simp [w142498, v724479]

private theorem w069511 (m : ℕ) : ContDiff ℝ ∞ (w142498 : v506607 m → ℝ) := by
  unfold w142498
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem w584610 {m : ℕ} (u : v506607 m) : 0 ≤ w142498 u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem w116416 {R t : ℝ} (ht : t < R ^ 2) :
    HasDerivAt (fun s => (R ^ 2 - s)⁻¹) ((R ^ 2 - t) ^ 2)⁻¹ t := by
  have h := ((hasDerivAt_id t).const_sub (R ^ 2)).inv (sub_ne_zero.2 (ne_of_gt ht))
  convert h using 1
  · ext s
    simp
  · simp

private theorem w287029 {R t : ℝ} (ht : t < R ^ 2) :
    HasDerivAt (fun s => ((R ^ 2 - s) ^ 2)⁻¹) (2 * (R ^ 2 - t) / ((R ^ 2 - t) ^ 2) ^ 2) t := by
  have w713276 : (R ^ 2 - t) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 (ne_of_gt ht))
  have h1 : HasDerivAt (fun s => R ^ 2 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (R ^ 2)
  have h3 := (h1.pow 2).inv w713276
  convert h3 using 1
  norm_num

private theorem w354876 {R t : ℝ} (ht : t < R ^ 2) :
    0 ≤ deriv (fun s => (R ^ 2 - s)⁻¹) t := by
  rw [(w116416 ht).deriv]
  positivity

private theorem w894228 {R t : ℝ} (ht : t < R ^ 2) :
    0 ≤ deriv (deriv fun s => (R ^ 2 - s)⁻¹) t := by
  have w000881 : deriv (fun s => (R ^ 2 - s)⁻¹) =ᶠ[𝓝 t] fun s => ((R ^ 2 - s) ^ 2)⁻¹ := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact (w116416 hs).deriv
  rw [w000881.deriv_eq, (w287029 ht).deriv]
  have : 0 < R ^ 2 - t := sub_pos.2 ht
  positivity

theorem w346103 (hL : w566298) {n : ℕ} {R : ℝ} (hR : 0 < R) :
    w737356 (ball (0 : v506607 n) R) := by
  obtain ⟨-, hcomp, hchain, w654061⟩ := hL
  set χ : ℝ → ℝ := fun s => (R ^ 2 - s)⁻¹ with hχ
  set f : Fin n → v506607 n → ℝ := fun j => w142498 ∘ v724479 j with hf
  have w100693 : ∀ j y, f j y = ‖y j‖ ^ 2 := fun j y => w935817 j y
  have w617859 : ∀ j, ContDiff ℝ ∞ (f j) := fun j =>
    (w069511 1).comp ((v724479 j).contDiff.restrict_scalars ℝ)
  have hlt : ∀ y ∈ ball (0 : v506607 n) R, ∀ j, f j y < R ^ 2 := by
    intro y hy j
    rw [w100693]
    have h1 : ‖y j‖ < R := lt_of_le_of_lt (norm_le_pi_norm y j) (by simpa using hy)
    exact pow_lt_pow_left₀ h1 (norm_nonneg _) (by norm_num)
  have w341722 : ∀ t, t < R ^ 2 → ContDiffAt ℝ ∞ χ t := fun t ht =>
    (contDiffAt_const.sub contDiffAt_id).inv (sub_ne_zero.2 (ne_of_gt ht))
  have w220495 : ∀ y ∈ ball (0 : v506607 n) R, ∀ j, ContDiffAt ℝ ∞ (χ ∘ f j) y := fun y hy j =>
    (w341722 _ (hlt y hy j)).comp y (w617859 j).contDiffAt
  refine ⟨isOpen_ball, fun y => ∑ j, (χ ∘ f j) y, ?_, ?_, ?_⟩
  · intro y hy
    exact (ContDiffAt.sum fun j _ => w220495 y hy j).contDiffWithinAt
  · intro y hy v
    rw [w165605 Finset.univ (fun j => χ ∘ f j) (fun j _ => (w220495 y hy j).of_le (by simp))]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [hchain (v506607 n) χ (f j) y v ((w617859 j).contDiffAt.of_le (by simp))
      ((w341722 _ (hlt y hy j)).of_le (by simp))]
    have w052155 : 0 ≤ w292380 (f j) y v := by
      rw [hf, hcomp (v506607 n) (v506607 1) w142498 (v724479 j) y v ((w069511 1).contDiffAt.of_le (by simp))
        ((v724479 j).analyticAt y), (w654061 1 _ _).1]
      exact w584610 _
    have := w354876 (hlt y hy j)
    have := w894228 (hlt y hy j)
    positivity
  · intro a
    set A := max a 1 with hA
    set r := Real.sqrt (R ^ 2 - A⁻¹) with hr
    have w921895 : 0 < A := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hrR : r < R := (Real.sqrt_lt' hR).2 (by have := inv_pos.2 w921895; linarith)
    have hsub : {y ∈ ball (0 : v506607 n) R | ∑ j, (χ ∘ f j) y ≤ a} ⊆ closedBall 0 r := by
      rintro y ⟨hy, hya⟩
      rw [mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
      have hpos : ∀ k, 0 < R ^ 2 - f k y := fun k => sub_pos.2 (hlt y hy k)
      have hle : (χ ∘ f j) y ≤ A := by
        refine le_trans ?_ (le_trans hya (le_max_left _ _))
        exact Finset.single_le_sum (f := fun k => (χ ∘ f k) y)
          (fun k _ => inv_nonneg.2 (hpos k).le) (Finset.mem_univ j)
      have h2 : A⁻¹ ≤ R ^ 2 - f j y := by
        have := (inv_le_comm₀ (hpos j) w921895).1 hle
        exact this
      rw [w100693] at h2
      have h3 := Real.abs_le_sqrt (x := ‖y j‖) (y := R ^ 2 - A⁻¹) (by linarith)
      rwa [abs_of_nonneg (norm_nonneg _)] at h3
    have hcont : ContinuousOn (fun y => ∑ j, (χ ∘ f j) y) (closedBall (0 : v506607 n) r) := by
      intro y hy
      have hy' : y ∈ ball (0 : v506607 n) R := mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hy) hrR)
      exact (ContDiffAt.sum fun j _ => w220495 y hy' j).continuousAt.continuousWithinAt
    have hclosed := hcont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic (t := Iic a)
    refine (isCompact_closedBall (0 : v506607 n) r).of_isClosed_subset ?_ ?_
    · convert hclosed using 1
      ext y
      constructor
      · intro hy
        exact ⟨hsub hy, hy.2⟩
      · rintro ⟨hy, hya⟩
        exact ⟨mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hy) hrR), hya⟩
    · exact hsub

end w439130.w772194.w438592.w107505.w365385
