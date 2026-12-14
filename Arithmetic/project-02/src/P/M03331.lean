import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w540913

theorem w322135 {Y : Type} (f : Y → ℂ) {φ ψ : Y → ℝ} (x : Y) (h : ψ x ≤ φ x) :
    wt f φ x ≤ wt f ψ x := by
  unfold wt
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.2 (neg_le_neg h)

theorem w901305 {Y : Type} [TopologicalSpace Y] {f : Y → ℂ} {φ : Y → ℝ} {s : Set Y}
    (hf : ContinuousOn f s) (hφ : ContinuousOn φ s) : ContinuousOn (wt f φ) s := by
  unfold wt
  exact ENNReal.continuous_ofReal.comp_continuousOn
    (((continuous_norm.comp_continuousOn hf).pow 2).mul
      (Real.continuous_exp.comp_continuousOn hφ.neg))

end w540913

theorem w540913 : w650021 := by
  intro w537204 w172687 n Y _ _ C B φ F M hC w536209 w020163 w873894 hφc hφa hM hF
  have := hC.borel
  have hG : C.w265654 := w537204.germ n Y C hC
  have hMs : C.w370008 := w537204.mass n Y C hC
  have w541748 : ∀ k, B k ⊆ C.base := fun k => w873894 ▸ subset_iUnion B k
  have hS : ∀ k, MeasurableSet (C.p ⁻¹' B k) :=
    fun k => ((w020163 k).preimage hC.cont).measurableSet
  have w122950 : ∀ k, C.p ⁻¹' B k ⊆ C.v202846 := fun k => preimage_mono (w541748 k)
  have w654377 : ∀ k, (C.v243971 (B k)).w265654 :=
    fun k => w537204.germ n Y (C.v243971 (B k)) (hG.restrict (B k) (w020163 k) (w541748 k))
  have hFc : ∀ k, ContinuousOn (F k) (C.p ⁻¹' B k) := fun k =>
    ((w654377 k).smooth ℂ (F k) ((w654377 k).w499379 (F k) (hF k).1).1).1
  have hloc : ∀ x ∈ C.v202846, ∃ s > 0, ∃ b, ∀ᶠ k in atTop,
      DifferentiableOn ℂ (F k ∘ C.sec x) (ball (C.p x) s) ∧
        ∀ z ∈ ball (C.p x) s, ‖F k (C.sec x z)‖ ≤ b := by
    intro x hx
    obtain ⟨⟨O, hO, w538510⟩, -⟩ := hC.sec x hx
    have w547274 : C.sec x (C.p x) = x := hG.w752600 x hx
    have hψ : ContinuousAt (fun ξ => φ 0 (C.sec x ξ)) (C.p x) := by
      have : ContinuousOn (fun ξ => φ 0 (C.sec x ξ)) O :=
        (hφc 0).comp hO.2.2.1 (fun ξ hξ => by
          show C.p (C.sec x ξ) ∈ C.base
          rw [hO.2.2.2 ξ hξ]; exact hO.2.1 hξ)
      exact this.continuousAt (hO.1.mem_nhds w538510)
    have w000881 : ∀ᶠ ξ in 𝓝 (C.p x), ξ ∈ O ∧ φ 0 (C.sec x ξ) < φ 0 x + 1 := by
      refine (hO.1.eventually_mem w538510).and ?_
      have h0 : φ 0 (C.sec x (C.p x)) < φ 0 x + 1 := by rw [w547274]; linarith
      exact hψ.eventually (gt_mem_nhds h0)
    obtain ⟨ρ, hρ, w026508⟩ := Metric.eventually_nhds_iff_ball.1 w000881
    have w157310 : 0 < ρ / 2 := by positivity
    have w610352 : closedBall (C.p x) (ρ / 2) ⊆ ball (C.p x) ρ := closedBall_subset_ball (by linarith)
    have w660186 : ∀ ξ ∈ ball (C.p x) (ρ / 2), ξ ∈ O ∧ φ 0 (C.sec x ξ) < φ 0 x + 1 :=
      fun ξ hξ => w026508 ξ (w610352 (ball_subset_closedBall hξ))
    obtain ⟨K, hK⟩ : ∃ K, closedBall (C.p x) (ρ / 2) ⊆ B K := by
      refine (isCompact_closedBall (C.p x) (ρ / 2)).elim_directed_cover B w020163 ?_ w536209.directed_le
      rw [w873894]; exact fun ξ hξ => hO.2.1 (w026508 ξ (w610352 hξ)).1
    have w291618 : C.w166675 (ball (C.p x) (ρ / 2)) (C.sec x) :=
      ⟨isOpen_ball, fun ξ hξ => hO.2.1 (w660186 ξ hξ).1,
        hO.2.2.1.mono (fun ξ hξ => (w660186 ξ hξ).1), fun ξ hξ => hO.2.2.2 ξ (w660186 ξ hξ).1⟩
    have hV0 : volume (ball (0 : w772194.v506607 n) (ρ / 2 / 2)) ≠ 0 :=
      (Metric.measure_ball_pos volume _ (by positivity)).ne'
    have w509353 : volume (ball (0 : w772194.v506607 n) (ρ / 2 / 2)) ≠ ⊤ := measure_ball_lt_top.ne
    have hQ : ENNReal.ofReal (Real.exp (φ 0 x + 1)) * M /
        volume (ball (0 : w772194.v506607 n) (ρ / 2 / 2)) ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM.ne) hV0
    refine ⟨ρ / 2 / 2, by positivity, √((ENNReal.ofReal (Real.exp (φ 0 x + 1)) * M /
      volume (ball (0 : w772194.v506607 n) (ρ / 2 / 2))).toReal), ?_⟩
    filter_upwards [eventually_ge_atTop K] with k hk
    have w421561 : ball (C.p x) (ρ / 2) ⊆ B k := ball_subset_closedBall.trans (hK.trans (w536209 hk))
    have w134528 : (C.v243971 (B k)).w166675 (ball (C.p x) (ρ / 2)) (C.sec x) :=
      ⟨w291618.1, w421561, w291618.2.2.1, w291618.2.2.2⟩
    have hdiff : DifferentiableOn ℂ (F k ∘ C.sec x) (ball (C.p x) (ρ / 2)) :=
      ((w654377 k).w499379 (F k) (hF k).1).2.2 _ _ w134528
    refine ⟨hdiff.mono (ball_subset_ball (by linarith)), fun z hz => ?_⟩
    have w750357 : ball z (ρ / 2 / 2) ⊆ ball (C.p x) (ρ / 2) := by
      intro w hw
      rw [mem_ball] at hw hz ⊢
      calc dist w (C.p x) ≤ dist w z + dist z (C.p x) := dist_triangle _ _ _
        _ < ρ / 2 / 2 + ρ / 2 / 2 := add_lt_add hw hz
        _ = ρ / 2 := by ring
    have w495259 := ((w537204.w499379 n (ball (C.p x) (ρ / 2)) isOpen_ball).1 _ hdiff).2 z (ρ / 2 / 2)
      (by positivity) w750357
    rw [Measure.addHaar_ball_center] at w495259
    have hint : ∫⁻ w in ball z (ρ / 2 / 2), ENNReal.ofReal (‖(F k ∘ C.sec x) w‖ ^ 2) ≤
        ENNReal.ofReal (Real.exp (φ 0 x + 1)) * M := by
      calc ∫⁻ w in ball z (ρ / 2 / 2), ENNReal.ofReal (‖(F k ∘ C.sec x) w‖ ^ 2)
          ≤ ∫⁻ w in ball (C.p x) (ρ / 2), ENNReal.ofReal (‖(F k ∘ C.sec x) w‖ ^ 2) :=
            lintegral_mono_set w750357
        _ ≤ ∫⁻ w in ball (C.p x) (ρ / 2),
            ENNReal.ofReal (Real.exp (φ 0 x + 1)) * wt (F k) (φ k) (C.sec x w) := by
          refine setLIntegral_mono' measurableSet_ball fun w hw => ?_
          have h1 : φ k (C.sec x w) ≤ φ 0 (C.sec x w) := hφa (Nat.zero_le k) _
          have h2 := (w660186 w hw).2
          unfold wt
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          apply ENNReal.ofReal_le_ofReal
          have h3 : 1 ≤ Real.exp (φ 0 x + 1) * Real.exp (-φ k (C.sec x w)) := by
            rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
          have h4 : 0 ≤ ‖F k (C.sec x w)‖ ^ 2 := by positivity
          simp only [Function.comp]
          nlinarith
        _ = ENNReal.ofReal (Real.exp (φ 0 x + 1)) *
            ∫⁻ y in C.sec x '' ball (C.p x) (ρ / 2), wt (F k) (φ k) y ∂C.μ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            (hMs.w605475 _ _ w291618).2 (wt (F k) (φ k))]
        _ ≤ ENNReal.ofReal (Real.exp (φ 0 x + 1)) *
            ∫⁻ y in C.p ⁻¹' B k, wt (F k) (φ k) y ∂C.μ := by
          gcongr
          rintro _ ⟨w, hw, rfl⟩
          show C.p (C.sec x w) ∈ B k
          rw [w291618.2.2.2 w hw]; exact w421561 hw
        _ ≤ _ := by gcongr; exact (hF k).2
    have h5 : ENNReal.ofReal (‖(F k ∘ C.sec x) z‖ ^ 2) ≤ ENNReal.ofReal (Real.exp (φ 0 x + 1)) * M /
        volume (ball (0 : w772194.v506607 n) (ρ / 2 / 2)) :=
      (ENNReal.le_div_iff_mul_le (Or.inl hV0) (Or.inl w509353)).2 (w495259.trans hint)
    have w911673 := Real.abs_le_sqrt ((ENNReal.ofReal_le_iff_le_toReal hQ).1 h5)
    rwa [abs_norm] at w911673
  obtain ⟨G, ν, hν, w941003, hconv⟩ := w172687 n Y C F hC hloc
  have w568790 : ContinuousOn G C.v202846 := (hG.smooth ℂ G (hG.w499379 G w941003).1).1
  have w574495 : ∀ j, ∫⁻ y in C.p ⁻¹' B j, wt G (φ j) y ∂C.μ ≤ M := by
    intro j
    have hjm : ∀ k, j ≤ ν (k + j) := fun k => (Nat.le_add_left j k).trans hν.le_apply
    calc ∫⁻ y in C.p ⁻¹' B j, wt G (φ j) y ∂C.μ
        = ∫⁻ y in C.p ⁻¹' B j, liminf (fun k => wt (F (ν (k + j))) (φ j) y) atTop ∂C.μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem (hS j)] with y hy
          refine (Tendsto.liminf_eq ?_).symm
          have h1 := (hconv y (w122950 j hy)).comp (tendsto_add_atTop_nat j)
          have h2 : Continuous fun c : ℂ => ENNReal.ofReal (‖c‖ ^ 2 * Real.exp (-φ j y)) :=
            ENNReal.continuous_ofReal.comp ((continuous_norm.pow 2).mul continuous_const)
          exact h2.continuousAt.tendsto.comp h1
      _ ≤ liminf (fun k => ∫⁻ y in C.p ⁻¹' B j, wt (F (ν (k + j))) (φ j) y ∂C.μ) atTop :=
          lintegral_liminf_le' fun k => (w540913.w901305
            ((hFc _).mono (preimage_mono (w536209 (hjm k)))) ((hφc j).mono (w122950 j))).aemeasurable
              (hS j)
      _ ≤ M := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)
          calc ∫⁻ y in C.p ⁻¹' B j, wt (F (ν (k + j))) (φ j) y ∂C.μ
              ≤ ∫⁻ y in C.p ⁻¹' B j, wt (F (ν (k + j))) (φ (ν (k + j))) y ∂C.μ :=
                setLIntegral_mono' (hS j) fun y _ => w540913.w322135 _ y (hφa (hjm k) y)
            _ ≤ ∫⁻ y in C.p ⁻¹' B (ν (k + j)), wt (F (ν (k + j))) (φ (ν (k + j))) y ∂C.μ :=
                lintegral_mono_set (preimage_mono (w536209 (hjm k)))
            _ ≤ M := (hF _).2
  refine ⟨G, ν, hν, w941003, hconv, ?_⟩
  have hmono : ∀ y, Monotone fun j => (C.p ⁻¹' B j).indicator (wt G (φ j)) y := by
    intro y i j hij
    dsimp only
    by_cases hy : y ∈ C.p ⁻¹' B i
    · rw [indicator_of_mem hy, indicator_of_mem (preimage_mono (w536209 hij) hy)]
      exact w540913.w322135 _ y (hφa hij y)
    · rw [indicator_of_notMem hy]; exact zero_le
  calc ∫⁻ y, ⨆ k, wt G (φ k) y ∂C.μ
      = ∫⁻ y, ⨆ j, (C.p ⁻¹' B j).indicator (wt G (φ j)) y ∂C.μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hMs.w709814] with y hy
        have hy' : C.p y ∈ ⋃ k, B k := by rw [w873894]; exact hy
        obtain ⟨J, w513829⟩ := mem_iUnion.1 hy'
        refine le_antisymm (iSup_le fun k => ?_) (iSup_le fun j => ?_)
        · refine le_iSup_of_le (max k J) ?_
          show wt G (φ k) y ≤ (C.p ⁻¹' B (max k J)).indicator (wt G (φ (max k J))) y
          have hm : y ∈ C.p ⁻¹' B (max k J) := w536209 (le_max_right k J) w513829
          rw [indicator_of_mem hm]
          exact w540913.w322135 _ y (hφa (le_max_left k J) y)
        · exact le_iSup_of_le j (indicator_le_self _ _ y)
    _ = ⨆ j, ∫⁻ y, (C.p ⁻¹' B j).indicator (wt G (φ j)) y ∂C.μ :=
        lintegral_iSup' (fun j => (aemeasurable_indicator_iff (hS j)).2
          ((w540913.w901305 (w568790.mono (w122950 j)) ((hφc j).mono (w122950 j))).aemeasurable
            (hS j))) (ae_of_all _ hmono)
    _ ≤ M := iSup_le fun j => by rw [lintegral_indicator (hS j)]; exact w574495 j

end w439130.w705092.v651840
