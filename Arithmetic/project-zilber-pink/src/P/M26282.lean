import Mathlib
import P.M88794

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w810138.w468798

private lemma w891853 {n : Type} [Fintype n] [DecidableEq n]
    (f : Matrix n n ℝ →ₗ[ℝ] ℝ) (M : Matrix n n ℝ) :
    f M = ∑ i, ∑ j, f (Matrix.single i j 1) * M i j := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℝ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

private lemma w002152 (w030712 : w710860) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g' : ℕ} (u : E → w541248 g') {v : E} (hu : AnalyticAt ℂ u v) (w573381 : u v ∈ w624951 g')
    (i j : w768082 g') : AnalyticAt ℝ (fun y => w990159 (u y) i j) v :=
  ((w030712 g').2.1 i j (u v) w573381).comp hu.restrictScalars

theorem w838132 : w186610 := by
  intro w030712 w519286 g d e _ _ h S Γ hcov hpc g' X L ⟨w579066, σ, hσ, w000881⟩ p hp p' hp'
  by_contra hnot
  obtain ⟨f, hfx, w524057⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have w226572 : ∀ a ∈ L, f a = 0 := fun a ha => by
    have hmem : f a ∈ L.map f := Submodule.mem_map_of_mem ha
    rwa [w524057, Submodule.mem_bot] at hmem
  obtain ⟨G, hG⟩ : ∃ G : w541248 g' → ℝ, G = fun v => f (w990159 v) := ⟨_, rfl⟩
  have w415612 : ∀ v, G v = ∑ i, ∑ j, f (Matrix.single i j 1) * w990159 v i j := fun v => by
    rw [hG]; exact w891853 f _
  have hloc : ∀ᶠ w in 𝓝 w579066, (w, σ w) ∈ S ∧ G (X.pr (σ w).1) = G (X.pr (σ w579066).1) := by
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (w000881.and hσ.eventually_analyticAt)
    have hdiff : ∀ w ∈ ball w579066 r,
        HasFDerivAt (fun y => G (X.pr (σ y).1)) (0 : (d → ℂ) →L[ℝ] ℝ) w := by
      intro w hw
      obtain ⟨⟨hS, hL⟩, w688636⟩ := hball w hw
      have hτ : AnalyticAt ℂ (fun y => (σ y).1) w :=
        AnalyticAt.comp (f := σ) (g := Prod.fst) analyticAt_fst w688636
      have w683248 : AnalyticAt ℂ (fun y => X.pr (σ y).1) w :=
        AnalyticAt.comp (f := fun y => (σ y).1) (g := X.pr) (X.w464246 _ hS).1 hτ
      have hs := HasFDerivAt.sum (u := Finset.univ) fun i _ =>
        HasFDerivAt.sum (u := Finset.univ) fun j _ =>
          ((w002152 w030712 _ w683248 (X.w464246 _ hS).2 i j).differentiableAt.hasFDerivAt).const_mul
            (f (Matrix.single i j 1))
      have h0 : (∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, f (Matrix.single i j 1) •
          fderiv ℝ (fun y => w990159 (X.pr (σ y).1) i j) w) = 0 := by
        refine ContinuousLinearMap.ext fun z => ?_
        have hz := w226572 _ (hL z)
        rw [w891853] at hz
        simpa [w069117] using hz
      rw [h0] at hs
      have w990265 : (fun y => G (X.pr (σ y).1)) =
          fun y => ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ,
            f (Matrix.single i j 1) * w990159 (X.pr (σ y).1) i j := funext fun y => w415612 _
      rw [w990265]
      convert hs using 1
      ext y
      simp [Finset.sum_apply]
    have hconst : ∀ w ∈ ball w579066 r, G (X.pr (σ w).1) = G (X.pr (σ w579066).1) := fun w hw =>
      isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball w579066 r).isPreconnected
        (fun y hy => (hdiff y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => (hdiff y hy).fderiv) hw (mem_ball_self hr)
    filter_upwards [ball_mem_nhds w579066 hr] with w hw
    exact ⟨((hball w hw).1).1, hconst w hw⟩
  have w118007 : ∀ q ∈ S, AnalyticAt ℝ (fun q : w052118 g d e => G (X.pr q.2.1)) q := by
    intro q hq
    have w990265 : (fun q : w052118 g d e => G (X.pr q.2.1)) =
        fun q => ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ,
          f (Matrix.single i j 1) * w990159 (X.pr q.2.1) i j := funext fun q => w415612 _
    have hpq : AnalyticAt ℂ (fun q : w052118 g d e => X.pr q.2.1) q :=
      AnalyticAt.comp (f := fun q : w052118 g d e => q.2.1) (g := X.pr) (X.w464246 q hq).1
        (AnalyticAt.comp (f := Prod.snd) (g := Prod.fst) analyticAt_fst analyticAt_snd)
    rw [w990265]
    convert Finset.analyticAt_sum Finset.univ fun i _ => Finset.analyticAt_sum Finset.univ fun j _ =>
      (analyticAt_const (v := f (Matrix.single i j 1))).mul (w002152 w030712 _ hpq (X.w464246 q hq).2 i j) using 1
    ext y
    simp [Finset.sum_apply]
  have key : ∀ q ∈ S, G (X.pr q.2.1) = G (X.pr (σ w579066).1) := by
    intro q hq
    have hF := w519286 g d e h S Γ hcov hpc
      (fun q => ((G (X.pr q.2.1) - G (X.pr (σ w579066).1) : ℝ) : ℂ))
      (fun q hq => (Complex.ofRealCLM.analyticAt _).comp ((w118007 q hq).sub analyticAt_const))
      ⟨w579066, σ, hσ.continuousAt, hloc.mono fun w hw => ⟨hw.1, by simp [hw.2]⟩⟩ q hq
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hF)
  apply hfx
  have hp1 := key p hp
  have hp2 := key p' hp'
  rw [hG] at hp1 hp2
  rw [map_sub]
  simp only at hp1 hp2
  rw [hp1, hp2, sub_self]

end w810138.w468798
