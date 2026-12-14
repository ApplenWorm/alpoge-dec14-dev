import P.M61363
import P.M97394
import P.M70168

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194.w752200

open w439130.w772194

private lemma w547087 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (y v : E) (t : ℝ) :
    w292380 f y (t • v) = t ^ 2 * w292380 f y v := by
  unfold w292380
  have h1 : (I • (t • v)) = t • (I • v) := smul_comm I t v
  rw [h1]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma w446987 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (α β γ : ℝ) (v : E) :
    w292380 (fun x => α * f x + β * g x + γ) y v = α * w292380 f y v + β * w292380 g y v := by
  have hfe : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have w112245 : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ g x :=
    (hg.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have heq : fderiv ℝ (fun x => α * f x + β * g x + γ) =ᶠ[𝓝 y]
      fun x => α • fderiv ℝ f x + β • fderiv ℝ g x := by
    filter_upwards [hfe, w112245] with x hx1 hx2
    rw [fderiv_add_const]
    exact ((hx1.hasFDerivAt.const_mul α).add (hx2.hasFDerivAt.const_mul β)).fderiv
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold w292380
  have h2 : HasFDerivAt (fun x => α • fderiv ℝ f x + β • fderiv ℝ g x)
      (α • fderiv ℝ (fderiv ℝ f) y + β • fderiv ℝ (fderiv ℝ g) y) y :=
    (hf1.hasFDerivAt.const_smul α).add (hg1.hasFDerivAt.const_smul β)
  rw [heq.fderiv_eq, h2.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma w065248 {n : ℕ} (y : v506607 n) (t R : ℝ) (hy : ‖y‖ ≤ R) :
    w142498 (t • y) ≤ t ^ 2 * (n * R ^ 2) := by
  unfold w142498
  have h : ∀ i, ‖(t • y) i‖ ^ 2 ≤ t ^ 2 * R ^ 2 := by
    intro i
    rw [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_le_pi_norm y i).trans hy) 2) (sq_nonneg t)
  calc ∑ i, ‖(t • y) i‖ ^ 2 ≤ ∑ _i : Fin n, t ^ 2 * R ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ = t ^ 2 * (n * R ^ 2) := by simp; ring

private lemma w069511 {n : ℕ} : ContDiff ℝ 2 (w142498 : v506607 n → ℝ) := by
  unfold w142498
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem w723284 (hL : w566298) (hP : w743135) {n : ℕ} {κ : ℝ} {C : NNReal}
    (hE : ∀ k : v506607 n → ℝ, w735272 (ball 0 4) k → (∀ y ∈ ball 0 4, k y ≤ 0) → -κ ≤ k 0 →
      v296260 (ball 0 1) 1 k ≤ C)
    {W S : v506607 n → ℝ} {a : v506607 n} {s L : ℝ} (hs : 0 < s) (w262360 : 0 ≤ L)
    (hW : w735272 (ball a (8 * s)) W)
    (hS : ∀ z ∈ ball a (8 * s), ContDiffAt ℝ ∞ S z ∧ ∀ u, w292380 S z u ≤ L * w142498 u)
    (w328628 : ∀ z ∈ ball a (8 * s), W z ≤ S z) (ha : S a - W a + 64 * n * L * s ^ 2 ≤ κ) :
    ∫⁻ z in ball a (2 * s), ENNReal.ofReal (Real.exp (S z - W z)) ≤
      ENNReal.ofReal ((2 * s) ^ (2 * n)) * C := by
  set t : ℝ := 2 * s with w467053
  have ht : 0 < t := by positivity
  set c : ℝ := 64 * n * L * s ^ 2 with w215133
  set w255389 : v506607 n → v506607 n := fun ζ => a + t • ζ with w133410
  have w111758 : Continuous w255389 := continuous_const.add (continuous_const_smul t)
  have w531917 : ∀ ζ ∈ ball (0 : v506607 n) 4, w255389 ζ ∈ ball a (8 * s) := by
    intro ζ hζ
    rw [mem_ball, dist_eq_norm] at hζ ⊢
    rw [sub_zero] at hζ
    simp only [w255389, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    nlinarith
  have w758217 : w255389 = fun ζ => a + (t : ℂ) • ζ := by
    funext ζ; simp [w255389, Complex.coe_smul]
  have w670840 : ∀ ζ, HasFDerivAt (𝕜 := ℂ) w255389 ((t : ℂ) • ContinuousLinearMap.id ℂ (v506607 n)) ζ := by
    intro ζ
    rw [w758217]
    exact ((hasFDerivAt_id ζ).const_smul (t : ℂ)).const_add a
  have w348404 : ∀ ζ, AnalyticAt ℂ w255389 ζ := by
    intro ζ
    rw [w758217]
    exact analyticAt_const.add
      (((t : ℂ) • ContinuousLinearMap.id ℂ (v506607 n)).analyticAt ζ)
  have w543158 : ∀ ζ v, fderiv ℂ w255389 ζ v = t • v := by
    intro ζ v
    rw [(w670840 ζ).fderiv]
    simp [Complex.coe_smul]
  set W' : v506607 n → ℝ := fun ζ => W (w255389 ζ) with w289850
  have hW' : w735272 (ball 0 4) W' := by
    obtain ⟨⟨w344676, hbdd⟩, w850081⟩ := hW
    refine ⟨⟨w344676.comp w111758.continuousOn w531917, ?_⟩, ?_⟩
    · intro y hy
      obtain ⟨b, hb⟩ := hbdd (w255389 y) (w531917 y hy)
      exact ⟨b, (w111758.tendsto y).eventually hb⟩
    · intro y v w573381
      have key : ∀ ζ : ℂ, w255389 (y + ζ • v) = w255389 y + ζ • (t • v) := by
        intro ζ
        simp only [w255389, smul_add, add_assoc, smul_comm t ζ v]
      have := w850081 (w255389 y) (t • v) (fun ζ hζ => by rw [← key]; exact w531917 _ (w573381 ζ hζ))
      simpa only [W', key] using this
  set G : v506607 n → ℝ := fun x => -1 * S x + L * w142498 (x - a) + -c with w540422
  have w729317 : ContDiff ℝ 2 (fun x : v506607 n => w142498 (x - a)) :=
    w069511.comp (contDiff_id.sub contDiff_const)
  have w688451 : ∀ x ∈ ball a (8 * s), ContDiffAt ℝ 2 G x := by
    intro x hx
    have hS2 : ContDiffAt ℝ 2 S x := (hS x hx).1.of_le (by norm_cast)
    exact ((contDiffAt_const.mul hS2).add (contDiffAt_const.mul w729317.contDiffAt)).add contDiffAt_const
  have w900774 : ∀ x u, w292380 (fun x : v506607 n => w142498 (x - a)) x u = w142498 u := by
    intro x u
    have hfd : HasFDerivAt (𝕜 := ℂ) (fun x : v506607 n => x - a) (ContinuousLinearMap.id ℂ (v506607 n)) x :=
      (hasFDerivAt_id x).sub_const a
    have han : AnalyticAt ℂ (fun x : v506607 n => x - a) x :=
      (ContinuousLinearMap.id ℂ (v506607 n)).analyticAt x |>.sub analyticAt_const
    have := hL.2.1 (v506607 n) (v506607 n) w142498 (fun x : v506607 n => x - a) x u
      w069511.contDiffAt han
    rw [hfd.fderiv] at this
    simp only [ContinuousLinearMap.id_apply] at this
    rw [show (fun x : v506607 n => w142498 (x - a)) = w142498 ∘ (fun x : v506607 n => x - a) from rfl, this]
    exact (hL.2.2.2 n (x - a) u).1
  have w876132 : ∀ x ∈ ball a (8 * s), ∀ u, w292380 G x u = -1 * w292380 S x u + L * w142498 u := by
    intro x hx u
    have hS2 : ContDiffAt ℝ 2 S x := (hS x hx).1.of_le (by norm_cast)
    rw [w540422, w446987 hS2 w729317.contDiffAt (-1) L (-c) u, w900774]
  set Q : v506607 n → ℝ := fun ζ => G (w255389 ζ) with w282223
  have hQ : ∀ z ∈ ball (0 : v506607 n) 4, ContDiffAt ℝ 2 Q z ∧ ∀ v, 0 ≤ w292380 Q z v := by
    intro z hz
    have hx := w531917 z hz
    have w731473 : ContDiff ℝ 2 w255389 := contDiff_const.add (contDiff_id.const_smul t)
    refine ⟨(w688451 _ hx).comp z w731473.contDiffAt, fun v => ?_⟩
    · have := hL.2.1 (v506607 n) (v506607 n) G w255389 z v (w688451 _ hx) (w348404 z)
      rw [show Q = G ∘ w255389 from rfl, this, w543158, w547087, w876132 _ hx]
      have h1 := (hS _ hx).2 v
      have : 0 ≤ -1 * w292380 S (w255389 z) v + L * w142498 v := by linarith
      positivity
  have hk := w451169.w746092 hP isOpen_ball hW' hQ
  have w051404 : ∀ ζ ∈ ball (0 : v506607 n) 4, L * w142498 (w255389 ζ - a) ≤ c := by
    intro ζ hζ
    rw [mem_ball, dist_zero_right] at hζ
    have h1 := w065248 ζ t 4 hζ.le
    simp only [w255389, add_sub_cancel_left]
    calc L * w142498 (t • ζ) ≤ L * (t ^ 2 * (n * 4 ^ 2)) := mul_le_mul_of_nonneg_left h1 w262360
      _ = c := by rw [w215133, w467053]; ring
  have w145672 : ∀ ζ, (W' + Q) ζ = W (w255389 ζ) - S (w255389 ζ) + L * w142498 (w255389 ζ - a) - c := by
    intro ζ; simp only [Pi.add_apply, W', Q, G]; ring
  have w749115 := hE (W' + Q) hk (fun y hy => by
      rw [w145672]; have := w328628 _ (w531917 y hy); have := w051404 y hy; linarith)
    (by
      rw [w145672]
      have h0 : w255389 0 = a := by simp [w255389]
      rw [h0, sub_self]
      have : w142498 (0 : v506607 n) = 0 := by simp [w142498]
      rw [this]; linarith)
  rw [w899319.w322461 _ a ht]
  refine mul_le_mul' le_rfl (le_trans ?_ w749115)
  unfold v296260
  refine setLIntegral_mono' measurableSet_ball fun ζ hζ => ?_
  apply ENNReal.ofReal_le_ofReal
  rw [Pi.one_apply, one_mul, w145672]
  apply Real.exp_le_exp.2
  have := w051404 ζ (ball_subset_ball (by norm_num) hζ)
  simp only [w255389] at this ⊢
  linarith

end w439130.w772194.w752200
