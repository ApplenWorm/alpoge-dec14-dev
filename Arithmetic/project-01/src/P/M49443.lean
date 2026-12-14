import P.M47487
import P.M86614

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory
open scoped ContDiff

namespace w675311.w776185

theorem w084848 : w143577 → w559706 → w527398 := by
  intro hD hA
  refine ⟨fun n => ?_, ?_⟩
  · obtain ⟨κ, h1, h2, h3, h4, h5⟩ := w248003.w818079 n
    exact ⟨κ, ⟨isCompact_closedBall _ _, h1, h2⟩, h3, h4, h5⟩
  intro n V _ _ _ G κ hκ
  haveI : CompleteSpace V := FiniteDimensional.complete ℂ V
  have w484959 : Continuous κ := hκ.test.2.1.continuous
  have w450000 : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0 := hκ.test.2.2
  have ev : ∀ z, κ (-z) = κ z := fun z => by
    have h := hκ.w645499 (-1) z (by simp)
    rwa [neg_one_smul] at h
  obtain ⟨Φ, hΦ⟩ := w248003.w151710 G.a G.b
  obtain ⟨ι, hι⟩ := w248003.w129363 G.i
  obtain ⟨B, hB⟩ := w248003.w922166 G.q
  have hd : ∀ (f : E n → V) (y : E n), G.w544493 f y = Φ (fderiv ℝ f y) := fun f y => (hΦ (fderiv ℝ f y)).symm
  refine ⟨‖ι‖, fun ε hε K f hf => ?_⟩
  have hh : ∀ g : E n → V, Continuous g →
      G.hom κ ε g = fun y => ∫ p, (κ p.1 • -ι p.1) (g (y - p.2 • p.1)) ∂w248003.v885041 n ε := by
    intro g hg
    funext y
    rw [← w248003.w891602 w484959 w450000 hε.le ι hg y]
    simp only [w451715.hom, hι]
  have hfc : Continuous f := hf.2.1.continuous
  have m1 : Measurable fun z : E n => ε • z := (continuous_const_smul ε).measurable
  have w066881 : Measurable fun p : E n × ℝ => p.2 • p.1 := (continuous_snd.smul continuous_fst).measurable
  have A1 := hA n V V (E n) volume (fun z => ε • z) K f m1 hf
  have A2 := hA n V V (E n × ℝ) (w248003.v885041 n ε) (fun p => p.2 • p.1) K f w066881 hf
  have ci : Continuous fun p : E n × ℝ => -ι p.1 := (ι.continuous.comp continuous_fst).neg
  obtain ⟨t1, d1⟩ := A1.2 (fun z => κ z • ContinuousLinearMap.id ℝ V) ε
    (w248003.w944729 w484959 w450000 (g := fun _ => ContinuousLinearMap.id ℝ V) continuous_const)
    (Eventually.of_forall fun z h => w248003.w221125 w450000 hε.le le_rfl h)
  obtain ⟨t2, d2⟩ := A2.2 (fun p => κ p.1 • -ι p.1) ε (w248003.w430677 w484959 w450000 ε ci) (w248003.w652699 w450000 ε fun p => -ι p.1)
  have w368369 : v359570 (cthickening ε K) (w228493 κ ε f) := t1
  have w282388 : ∀ y X, fderiv ℝ (w228493 κ ε f) y X = ∫ z, κ z • fderiv ℝ f (y - ε • z) X := d1
  have w627172 : v359570 K (G.w544493 f) := by
    refine ⟨hf.1, contDiff_iff_contDiffAt.2 fun y => ?_, fun y hy => ?_⟩
    · have h := hD n V G f y hf.2.1.contDiffAt
      exact h.1.add h.2.1
    · have h : f =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hf.1.isClosed.isOpen_compl.mem_nhds hy] with w hw using hf.2.2 w hw
      rw [hd, h.fderiv_eq]
      simp
  have w133764 : ∀ w X, ι X (Φ (fderiv ℝ f w)) + Φ (ι X ∘L fderiv ℝ f w) = fderiv ℝ f w X := by
    intro w X
    obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hD n V G f w hf.2.1.contDiffAt
    have h1 : (fun z => G.i X (f z)) = ι X ∘ f := funext fun z => (hι X (f z)).symm
    have h2 := ((ι X).hasFDerivAt.comp w (hf.2.1.differentiable (by simp) w).hasFDerivAt).fderiv
    have h3 := h X
    rw [hd, hd, h1, h2, ← hι] at h3
    exact h3
  refine ⟨w368369, by rw [hh f hfc]; exact t2, ?_, ?_, w627172, ?_, ?_, fun K' f' c hf' => ⟨?_, ?_, ?_⟩⟩
  · have w919495 : Integrable κ := w484959.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall 0 1) w450000)
    have h := A1.1 κ (w228493 κ ε f) w919495 hκ.nonneg w368369.2.1.continuous
      fun y => w248003.w959339 hκ.nonneg fun z => f (y - ε • z)
    rwa [hκ.mass, one_mul] at h
  · have h := A2.1 (fun p => κ p.1 • ‖ι‖) _ (w248003.w430677 w484959 w450000 ε (g := fun _ => ‖ι‖) continuous_const)
      (fun p => mul_nonneg (hκ.nonneg p.1) (norm_nonneg ι)) t2.2.1.continuous
      fun y => w248003.w985952 w484959 w450000 hκ.nonneg ε ι hfc y
    rw [w248003.w319185 w484959 w450000 hκ.mass hε.le] at h
    rw [hh f hfc]
    exact h
  · funext y
    rw [hd, w248003.v796371 w484959 w450000 ε Φ hf.2.1 y (w282388 y)]
    simp only [w228493, hd]
  · funext y
    rw [hh f hfc, hh _ w627172.2.1.continuous, Pi.add_apply, Pi.sub_apply]
    simp only [hd]
    exact w248003.v029260 w484959 w450000 hκ.mass hε.le ι Φ hf.2.1 w133764 y (d2 y)
  · have w171610 : Continuous f' := hf'.2.1.continuous
    funext y
    have w674330 := w248003.w944729 w484959 w450000 (g := fun z => c • f (y - ε • z)) (by fun_prop)
    have w399631 := w248003.w944729 w484959 w450000 (g := fun z => f' (y - ε • z)) (by fun_prop)
    simp only [w228493, Pi.add_apply, Pi.smul_apply, smul_add]
    rw [integral_add w674330 w399631, ← integral_smul]
    simp only [smul_comm c (κ _)]
  · have w171610 : Continuous f' := hf'.2.1.continuous
    have hc : Continuous (c • f) := hfc.const_smul c
    rw [hh _ (hc.add w171610), hh f hfc, hh f' w171610]
    funext y
    have w674330 := w248003.w699208 w484959 w450000 ε ι hc y
    have w399631 := w248003.w699208 w484959 w450000 ε ι w171610 y
    have e : ∀ (p : E n × ℝ) (v : V), (κ p.1 • -ι p.1) (c • v) = c • (κ p.1 • -ι p.1) v := by
      intro p v
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, hι, map_smul, smul_neg,
        smul_comm c (κ _)]
    simp only [Pi.add_apply, map_add]
    rw [integral_add w674330 w399631]
    simp only [Pi.smul_apply, e, integral_smul]
  · simp only [w228493, ← hB]
    exact w248003.w426733 w484959 w450000 ev ε B hf.1 hf'.1 hfc hf'.2.1.continuous hf.2.2 hf'.2.2

end w675311.w776185
