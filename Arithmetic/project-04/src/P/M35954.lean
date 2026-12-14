import P.M61363
import P.M69410
import P.M67022
import P.M86756
import P.M02172

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex
namespace w439130.w772194

private theorem w904133 {f : ℂ → ℂ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    ContinuousOn (fun z => v809484 f z 1) (closedBall 0 1) := by
  have h := hf.fderiv.continuousOn
  unfold v809484
  fun_prop

private theorem w556160 {f : ℂ → ℂ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    ContinuousOn (fun z => w117638 f z 1) (closedBall 0 1) := by
  have h := hf.fderiv.continuousOn
  unfold w117638
  fun_prop

private theorem w076078 {f : ℂ → ℝ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    ContinuousOn (fun z => w292380 f z 1) (closedBall 0 1) := by
  have h := hf.fderiv.fderiv.continuousOn
  unfold w292380
  fun_prop

private theorem w968639 {f : ℂ → ℝ} (hf : AnalyticOnNhd ℝ f (closedBall 0 1)) :
    AnalyticOnNhd ℝ (fun t => (f t : ℂ)) (closedBall 0 1) := fun z hz =>
  Complex.ofRealCLM.analyticAt _ |>.comp (hf z hz)

private theorem w609836 {f : ℂ → ℝ} (hf : ContinuousOn f (closedBall 0 1)) :
    IntegrableOn f (ball (0 : ℂ) 1) :=
  (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private theorem w749760 {N : ℕ} {X : ℂ → v506607 N} {s : Set ℂ} (hX : ContinuousOn X s) :
    ContinuousOn (fun z => w142498 (X z)) s := by
  unfold w142498
  have : ∀ i, ContinuousOn (fun z => X z i) s := fun i => (continuous_apply i).comp_continuousOn hX
  fun_prop

private theorem w584023 {N : ℕ} {y : v506607 N} (hy : y ≠ 0) : 0 < w142498 y := by
  unfold w142498
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (by have := norm_pos_iff.mpr hi; positivity) (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i))

private theorem w941757 {N : ℕ} {X V : ℂ → v506607 N} {s : Set ℂ} (hX : ContinuousOn X s)
    (hV : ContinuousOn V s) (w966046 : ∀ z ∈ s, X z ≠ 0) : ContinuousOn (fun z => w189011 (X z) (V z)) s := by
  have h1 := w749760 hX
  have h2 := w749760 hV
  have h3 : ContinuousOn (fun z => star (X z) ⬝ᵥ V z) s := by
    unfold dotProduct
    have : ∀ i, ContinuousOn (fun z => X z i) s := fun i => (continuous_apply i).comp_continuousOn hX
    have : ∀ i, ContinuousOn (fun z => V z i) s := fun i => (continuous_apply i).comp_continuousOn hV
    simp only [Pi.star_apply]
    fun_prop
  unfold w189011
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
  have : 0 < w142498 (X z) := by
    unfold w142498
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (w966046 z hz)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => ‖X z j‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i))
  positivity

theorem w924670 : w285322 := by
  intro hL hG hR w147088 N T
  obtain ⟨C, hC⟩ := w285322.w542234.w261323 N T
  refine ⟨4 * C, ?_⟩
  intro X V A w755456 w245832 w029736 hS
  have hX := w755456.1
  have hV := w245832.1
  have w966046 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := by
    intro z hz h0
    have := w029736 z hz
    simp [h0] at this
    linarith
  set P : ℂ → ℂ := fun t => star (X t) ⬝ᵥ V t / w142498 (X t) with w799076
  obtain ⟨w773309, w104645, w712869⟩ := w285322.w542234.w755150 hX hV w966046
  obtain ⟨a, b, ha, hb, hab⟩ := w147088 P (fun z hz => w773309 z (sphere_subset_closedBall hz))
  have hPc : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 P z := fun z hz => (w773309 z hz).contDiffAt
  have hB := w285322.w650819.w196562 hG P a b hPc ha hb hab
  obtain ⟨w821773, w221389⟩ := hC X V w755456 w245832 w029736
  have ha' : ContinuousOn (deriv a) (closedBall 0 1) := ha.deriv.continuousOn
  have w049553 := w904133 w773309
  have w038587 := w556160 w773309
  have w674330 : IntegrableOn (fun z => ‖v809484 P z 1 - deriv a z‖ ^ 2) (ball (0 : ℂ) 1) :=
    w609836 (by fun_prop)
  have w514551 : IntegrableOn (fun z => ‖w117638 P z 1‖ ^ 2) (ball (0 : ℂ) 1) := w609836 (by fun_prop)
  refine ⟨a, ha, ?_, ?_⟩
  · calc ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2
        ≤ ∫ z in ball (0 : ℂ) 1, (2 * ‖v809484 P z 1‖ ^ 2 + 2 * ‖v809484 P z 1 - deriv a z‖ ^ 2) := by
          refine setIntegral_mono_on (w609836 (by fun_prop)) (w609836 (by fun_prop)) measurableSet_ball
            fun z _ => ?_
          have h := norm_sub_le (v809484 P z 1) (v809484 P z 1 - deriv a z)
          simp only [sub_sub_cancel] at h
          nlinarith [norm_nonneg (deriv a z), norm_nonneg (v809484 P z 1),
            norm_nonneg (v809484 P z 1 - deriv a z), sq_nonneg (‖v809484 P z 1‖ - ‖v809484 P z 1 - deriv a z‖)]
      _ = (2 * ∫ z in ball (0 : ℂ) 1, ‖v809484 P z 1‖ ^ 2) +
            2 * ∫ z in ball (0 : ℂ) 1, ‖v809484 P z 1 - deriv a z‖ ^ 2 := by
          rw [integral_add ((w609836 (by fun_prop)).const_mul 2) (w674330.const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ 4 * C := by
          have e1 : ∫ z in ball (0 : ℂ) 1, ‖v809484 P z 1‖ ^ 2 ≤ C := w821773
          have e2 : ∫ z in ball (0 : ℂ) 1, ‖w117638 P z 1‖ ^ 2 ≤ C := w221389
          linarith
  · set F : ℂ → ℝ := fun t => w189011 (X t) (V t) with w517647
    set e : ℂ → ℝ := fun z => w189011 (X z) (deriv X z) with w768611
    have w327966 : ContinuousOn X (closedBall 0 1) := hX.continuousOn
    have w658256 : ContinuousOn (deriv X) (closedBall 0 1) := hX.deriv.continuousOn
    have ce : ContinuousOn e (closedBall 0 1) := w941757 w327966 w658256 w966046
    have cF : ContinuousOn F (closedBall 0 1) := w941757 w327966 hV.continuousOn w966046
    have w399631 : IntegrableOn (fun z => w292380 F z 1) (ball (0 : ℂ) 1) := w609836 (w076078 w104645)
    have w905775 := w904133 (w968639 w104645)
    have w383179 := w556160 (w968639 w712869)
    have w532452 : IntegrableOn (fun z => 2 * (v809484 (fun t => (F t : ℂ)) z 1 *
        w117638 (fun t => (Real.log (w142498 (X t)) : ℂ)) z 1).re) (ball (0 : ℂ) 1) :=
      w609836 (by fun_prop)
    have key : w521612 X V a = ∫ z in ball (0 : ℂ) 1, (‖v809484 P z 1 - deriv a z‖ ^ 2 + w292380 F z 1 +
        ‖w117638 P z 1‖ ^ 2 + 2 * (v809484 (fun t => (F t : ℂ)) z 1 *
          w117638 (fun t => (Real.log (w142498 (X t)) : ℂ)) z 1).re) := by
      unfold w521612
      refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
      have hz' := ball_subset_closedBall hz
      exact w285322.w524846.w002007 X V a z (hX z hz') (hV z hz') (w966046 z hz')
    have s1 := integral_add ((w674330.add w399631).add w514551) w532452
    have s2 := integral_add (w674330.add w399631) w514551
    have w624511 := integral_add w674330 w399631
    simp only [Pi.add_apply] at s1 s2
    rw [key, s1, s2, w624511]
    have h3 : ∫ z in ball (0 : ℂ) 1, ‖w117638 P z 1‖ ^ 2 ≤ ∫ z in ball (0 : ℂ) 1, F z * e z := by
      refine setIntegral_mono_on w514551 (w609836 (cF.mul ce)) measurableSet_ball fun z hz => ?_
      have hz' := ball_subset_closedBall hz
      exact (w285322.w524846.w243398 X V z (hX z hz') (hV z hz') (w966046 z hz')).trans_eq (mul_comm _ _)
    have h4 : ∫ z in ball (0 : ℂ) 1, 2 * (v809484 (fun t => (F t : ℂ)) z 1 *
        w117638 (fun t => (Real.log (w142498 (X t)) : ℂ)) z 1).re ≤
        2 * A * (∫ z in ball (0 : ℂ) 1, e z) - 2 * ∫ z in ball (0 : ℂ) 1, F z * e z :=
      w285322.w479331.w527233 hL hG hR X V A hX hV w966046 hS
    have w261428 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have hA : 0 ≤ A := le_trans (((hR N 0).2 (X 1) (w966046 1 (sphere_subset_closedBall w261428))).2 (V 1)).2.1
      (hS 1 w261428).2
    have hE : ∫ z in ball (0 : ℂ) 1, e z ≤ w075430 X := by
      refine setIntegral_mono_on (w609836 ce) (w609836 (ContinuousOn.div (w749760 w658256) (w749760 w327966)
        fun z hz => (w584023 (w966046 z hz)).ne')) measurableSet_ball fun z hz => ?_
      exact (((hR N 0).2 (X z) (w966046 z (ball_subset_closedBall hz))).2 (deriv X z)).2.2.1
    have w120795 := mul_le_mul_of_nonneg_left hE (by linarith : (0 : ℝ) ≤ 2 * A)
    linarith

end w439130.w772194
