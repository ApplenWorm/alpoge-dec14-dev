import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194.w871986

private lemma w124187 {N : ℕ} (c : ℂ) (V : v506607 N) : w142498 (c • V) = ‖c‖ ^ 2 * w142498 V := by
  unfold w142498
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_pow]

private lemma w304483 {N : ℕ} (y V : v506607 N) (c : ℂ) :
    w189011 y (c • V) = ‖c‖ ^ 2 * w189011 y V := by
  unfold w189011
  rw [w124187, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma w584023 {N : ℕ} {y : v506607 N} (hy : y ≠ 0) : 0 < w142498 y := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by simpa using Function.ne_iff.mp hy
  unfold w142498
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma w941757 {N : ℕ} {A : Set ℂ} {y V : ℂ → v506607 N} (hy : ContinuousOn y A)
    (hV : ContinuousOn V A) (h0 : ∀ z ∈ A, y z ≠ 0) :
    ContinuousOn (fun z => w189011 (y z) (V z)) A := by
  have hn : ∀ {W : ℂ → v506607 N}, ContinuousOn W A → ContinuousOn (fun z => w142498 (W z)) A := by
    intro W hW
    unfold w142498
    exact continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn hW).norm.pow 2
  have hd : ContinuousOn (fun z => star (y z) ⬝ᵥ V z) A := by
    unfold dotProduct
    exact continuousOn_finsetSum _ fun i _ =>
      (((continuous_apply i).comp_continuousOn hy).star).mul ((continuous_apply i).comp_continuousOn hV)
  unfold w189011
  refine ContinuousOn.div (((hn hy).mul (hn hV)).sub (hd.norm.pow 2)) ((hn hy).pow 2) ?_
  intro z hz
  exact pow_ne_zero _ (w584023 (h0 z hz)).ne'

theorem w252244 {N : ℕ} {S : Set (v506607 N)} (hS : 0 ∉ S) {X : ℂ → v506607 N}
    (hX : DifferentiableOn ℂ X (ball 0 1)) (w356625 : ∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) {M : ℝ} (hM : 0 < M)
    (w619423 : 64 * M ^ 2 ≤ w189011 (X 0) (deriv X 0)) :
    ∃ g : ℂ → v506607 N, DifferentiableOn ℂ g (ball 0 M) ∧ (∀ z ∈ ball (0 : ℂ) M, g z ∈ S) ∧
      w189011 (g 0) (deriv g 0) = 1 ∧ ∀ z ∈ ball (0 : ℂ) M, w189011 (g z) (deriv g z) ≤ 16 := by
  classical
  obtain ⟨Y, w850221⟩ : ∃ Y : ℂ → v506607 N, Y = fun z => X (z / 2) := ⟨_, rfl⟩
  have w117673 : ∀ z ∈ ball (0 : ℂ) 2, z / 2 ∈ ball (0 : ℂ) 1 := by
    intro z hz
    simp only [mem_ball, dist_zero_right, norm_div] at hz ⊢
    rw [show ‖(2 : ℂ)‖ = 2 by simp]
    linarith
  have w052208 : ∀ z ∈ ball (0 : ℂ) 2, Y z ∈ S := fun z hz => by rw [w850221]; exact w356625 _ (w117673 z hz)
  have w597482 : ∀ z ∈ ball (0 : ℂ) 2, Y z ≠ 0 := fun z hz h => hS (h ▸ w052208 z hz)
  have w948063 : ∀ z ∈ ball (0 : ℂ) 2, HasDerivAt Y ((1 / 2 : ℂ) • deriv X (z / 2)) z := by
    intro z hz
    have h1 : HasDerivAt X (deriv X (z / 2)) (z / 2) :=
      (hX.differentiableAt (isOpen_ball.mem_nhds (w117673 z hz))).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => z / 2) (1 / 2) z := by
      simpa using (hasDerivAt_id z).div_const (2 : ℂ)
    rw [w850221]
    exact h1.scomp z h2
  have w393062 : DifferentiableOn ℂ Y (ball 0 2) := fun z hz =>
    (w948063 z hz).differentiableAt.differentiableWithinAt
  have w765714 : DifferentiableOn ℂ (deriv Y) (ball 0 2) := w393062.deriv isOpen_ball
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  set k : ℂ → ℝ := fun z => (1 - ‖z‖ ^ 2) ^ 2 * w189011 (Y z) (deriv Y z) with w082246
  have hk : ContinuousOn k (closedBall 0 1) := by
    refine ContinuousOn.mul (by fun_prop) ?_
    exact w941757 (w393062.continuousOn.mono hsub) (w765714.continuousOn.mono hsub)
      fun z hz => w597482 z (hsub hz)
  obtain ⟨z₀, hz₀, hmax⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn (nonempty_closedBall.2 zero_le_one) hk
  have w532320 : k 0 = (1 / 4) * w189011 (X 0) (deriv X 0) := by
    have h := (w948063 0 (mem_ball_self (by norm_num))).deriv
    have w590830 : Y 0 = X 0 := by rw [w850221]; simp
    simp only [w082246]
    rw [h, w304483, w590830, zero_div]
    norm_num
  set w892880 := k z₀ with w006910
  have w777822 : 16 * M ^ 2 ≤ w892880 := by
    have : k 0 ≤ k z₀ := hmax (mem_closedBall_self zero_le_one)
    rw [w532320] at this
    nlinarith
  have w965590 : 0 < w892880 := by nlinarith
  have w636986 : ‖z₀‖ ≤ 1 := by simpa using hz₀
  have w746705 : ‖z₀‖ < 1 := by
    rcases w636986.lt_or_eq with h | h
    · exact h
    · exfalso
      have : w892880 = 0 := by simp [w006910, w082246, h]
      linarith
  set a : ℝ := 1 - ‖z₀‖ ^ 2 with ha
  have w702062 : 0 < a := by nlinarith [norm_nonneg z₀]
  have w158765 : a ≤ 2 * (1 - ‖z₀‖) := by nlinarith [norm_nonneg z₀]
  set F₀ := w189011 (Y z₀) (deriv Y z₀) with hF₀
  have w107233 : w892880 = a ^ 2 * F₀ := rfl
  set μ := Real.sqrt w892880 with hμ
  have w714569 : 0 < μ := Real.sqrt_pos.2 w965590
  have w617221 : μ ^ 2 = w892880 := Real.sq_sqrt w965590.le
  have w045458 : 4 * M ≤ μ := Real.le_sqrt_of_sq_le (by nlinarith)
  set ρ : ℝ := a / μ with hρ
  have w083854 : 0 < ρ := div_pos w702062 w714569
  have w659444 : ρ ^ 2 * w892880 = a ^ 2 := by
    rw [hρ, div_pow, w617221]; field_simp
  obtain ⟨g, w799495⟩ : ∃ g : ℂ → v506607 N, g = fun w => Y (z₀ + (ρ : ℂ) * w) := ⟨_, rfl⟩
  have w167635 : ∀ w ∈ ball (0 : ℂ) M, ‖z₀ + (ρ : ℂ) * w‖ < 1 ∧ a / 4 ≤ 1 - ‖z₀ + (ρ : ℂ) * w‖ ^ 2 := by
    intro w hw
    have hw' : ‖w‖ < M := by simpa using hw
    have w013895 : ‖(ρ : ℂ) * w‖ < a / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg w083854.le]
      have : ρ * ‖w‖ < ρ * (μ / 4) := mul_lt_mul_of_pos_left (by linarith) w083854
      calc ρ * ‖w‖ < ρ * (μ / 4) := this
        _ = a / 4 := by rw [hρ]; field_simp
    have w631905 := norm_add_le z₀ ((ρ : ℂ) * w)
    set t := ‖z₀ + (ρ : ℂ) * w‖
    have w846707 : 0 ≤ t := norm_nonneg _
    constructor
    · nlinarith
    · nlinarith
  have hgmem : ∀ w ∈ ball (0 : ℂ) M, z₀ + (ρ : ℂ) * w ∈ ball (0 : ℂ) 2 := by
    intro w hw
    have := (w167635 w hw).1
    simp only [mem_ball, dist_zero_right]
    linarith
  have hgd : ∀ w ∈ ball (0 : ℂ) M, HasDerivAt g ((ρ : ℂ) • deriv Y (z₀ + (ρ : ℂ) * w)) w := by
    intro w hw
    have h1 : HasDerivAt Y (deriv Y (z₀ + (ρ : ℂ) * w)) (z₀ + (ρ : ℂ) * w) :=
      (w393062.differentiableAt (isOpen_ball.mem_nhds (hgmem w hw))).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => z₀ + (ρ : ℂ) * w) (ρ : ℂ) w := by
      simpa using ((hasDerivAt_id w).const_mul (ρ : ℂ)).const_add z₀
    rw [w799495]
    exact h1.scomp w h2
  have w687821 : ∀ w ∈ ball (0 : ℂ) M,
      w189011 (g w) (deriv g w) = ρ ^ 2 * w189011 (Y (z₀ + (ρ : ℂ) * w)) (deriv Y (z₀ + (ρ : ℂ) * w)) := by
    intro w hw
    rw [(hgd w hw).deriv, w304483, Complex.norm_real, Real.norm_of_nonneg w083854.le, w799495]
  have w281858 : (0 : ℂ) ∈ ball (0 : ℂ) M := mem_ball_self hM
  refine ⟨g, fun w hw => (hgd w hw).differentiableAt.differentiableWithinAt,
    fun w hw => by rw [w799495]; exact w052208 _ (hgmem w hw), ?_, ?_⟩
  · rw [w687821 0 w281858]
    simp only [mul_zero, add_zero]
    rw [← hF₀]
    have h3 : ρ ^ 2 * F₀ * w892880 = 1 * w892880 := by
      calc ρ ^ 2 * F₀ * w892880 = (ρ ^ 2 * w892880) * F₀ := by ring
        _ = a ^ 2 * F₀ := by rw [w659444]
        _ = 1 * w892880 := by rw [w107233, one_mul]
    exact mul_right_cancel₀ w965590.ne' h3
  · intro w hw
    rw [w687821 w hw]
    obtain ⟨w922698, hza⟩ := w167635 w hw
    set z := z₀ + (ρ : ℂ) * w
    set F := w189011 (Y z) (deriv Y z)
    have w881811 : (1 - ‖z‖ ^ 2) ^ 2 * F ≤ w892880 := hmax (by simpa using w922698.le)
    have hb : a ^ 2 / 16 ≤ (1 - ‖z‖ ^ 2) ^ 2 := by
      have h4 : 0 ≤ a / 4 := by positivity
      have := pow_le_pow_left₀ h4 hza 2
      linarith [show (a / 4) ^ 2 = a ^ 2 / 16 by ring]
    rcases le_or_gt F 0 with hF | hF
    · linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ρ) hF]
    · have h1 : a ^ 2 * F ≤ 16 * w892880 := by
        have := mul_le_mul_of_nonneg_right hb hF.le
        linarith
      have h2 : ρ ^ 2 * F * w892880 ≤ 16 * w892880 := by
        calc ρ ^ 2 * F * w892880 = (ρ ^ 2 * w892880) * F := by ring
          _ = a ^ 2 * F := by rw [w659444]
          _ ≤ 16 * w892880 := h1
      exact le_of_mul_le_mul_right (by linarith) w965590

end w439130.w772194.w871986
