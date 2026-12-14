import P.M68002

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w567096

theorem w020858 {ι : Type} [Fintype ι] {v w : ι → ℂ} (hw : 0 < w142498 w) (h : 16 * w142498 (v - w) ≤ w142498 w) :
    |Real.log (w142498 v) - Real.log (w142498 w)| ≤ 1 := by
  have h1 : w142498 v ≤ 2 * w142498 w + 2 * w142498 (v - w) := by simpa using w785054 w (v - w)
  have h2 : w142498 w ≤ 2 * w142498 v + 2 * w142498 (v - w) := by
    have e : w142498 ((-1 : ℂ) • (v - w)) = w142498 (v - w) := by simp only [w124187, norm_neg, norm_one, one_pow, one_mul]
    simpa [← e] using w785054 v ((-1 : ℂ) • (v - w))
  have w573381 : 0 < w142498 v := by linarith
  have he := Real.exp_one_gt_d9
  have key : ∀ {x y : ℝ}, 0 < x → 0 < y → x ≤ 5 / 2 * y → Real.log x - Real.log y ≤ 1 := fun {x y} hx hy hxy => by
    rw [← Real.log_div hx.ne' hy.ne', Real.log_le_iff_le_exp (div_pos hx hy), div_le_iff₀ hy]
    nlinarith
  rw [abs_le]
  exact ⟨by linarith [key hw w573381 (by linarith)], key w573381 hw (by linarith)⟩

end w567096

theorem w461940 : w392825 := by
  rintro - sh w938749 fl n X _ U B hU ⟨k, W, hW, hB⟩
  obtain ⟨a, A, hA, ha⟩ := w712994 fl hU hW fun x hx => (hB x hx).1
  obtain ⟨b, c, hc, C, hC, hb⟩ := w443034 sh w938749 hU hW
  obtain ⟨K, hK, w182131⟩ := w571811 U.Δ (a := 1) (b := a + 1 + b) (by omega)
  obtain ⟨L, hL, w642148⟩ := w571811 U.Δ (a := a) (b := (a + 1) * 2) (by omega)
  set M : ℝ := 16 * k * C ^ 2 * L * A with hM
  have w646646 : 0 ≤ M := by positivity
  obtain ⟨d, hd, hdc, w944241⟩ : ∃ d : ℝ, 0 < d ∧ d * K ≤ c ∧ d * (M + 1) ≤ 1 :=
    ⟨min (c / K) (1 / (M + 1)), by positivity, (le_div_iff₀ (by positivity)).1 (min_le_left _ _),
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)⟩
  refine ⟨a + 1 + b, d, hd, fun ξ r σ hσ hr ζ hζ => ?_⟩
  change r ≤ d * v455516 U.Δ ξ ^ (a + 1 + b) at hr
  have hξ : ξ ∈ ball ξ r := mem_ball_self (pos_of_mem_ball hζ)
  obtain ⟨w312309, w825392⟩ := hσ.2.2 ξ hξ
  have hρ : 0 < v455516 U.Δ ξ := (w206379 _ _).2 (w825392 ▸ hU.2.1 _ w312309)
  have hrc : r ≤ c * v455516 U.Δ ξ := by
    calc r ≤ d * (K * v455516 U.Δ ξ ^ 1) := hr.trans (mul_le_mul_of_nonneg_left (w182131 ξ) hd.le)
      _ = d * K * v455516 U.Δ ξ := by ring
      _ ≤ c * v455516 U.Δ ξ := by gcongr
  have hdiff : ‖(fun i => W i (σ ζ)) - fun i => W i (σ ξ)‖ ≤ C * d * v455516 U.Δ ξ ^ (a + 1) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine le_of_mul_le_mul_left ((hb ξ r σ hσ hrc i ζ hζ).trans ?_) (pow_pos hρ b)
    calc C * ‖ζ - ξ‖ ≤ C * (d * v455516 U.Δ ξ ^ (a + 1 + b)) := by
          gcongr
          exact (mem_ball_iff_norm.1 hζ).le.trans hr
      _ = _ := by ring
  rw [(hB _ w312309).2, (hB _ (hσ.2.2 ζ hζ).1).2]
  have hpos := (hB _ w312309).1
  refine w567096.w020858 hpos ?_
  have w800715 : v455516 U.Δ ξ ^ a ≤ A * v728589 W (σ ξ) := by simpa only [w825392] using ha _ w312309
  have w223204 : d ^ 2 * M ≤ 1 := by nlinarith [mul_nonneg hd.le w646646]
  calc 16 * w142498 ((fun i => W i (σ ζ)) - fun i => W i (σ ξ))
      ≤ 16 * (k * (C * d * v455516 U.Δ ξ ^ (a + 1)) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ((w975710 _).trans ?_) (by norm_num)
        rw [Fintype.card_fin]
        gcongr
    _ = 16 * k * C ^ 2 * d ^ 2 * v455516 U.Δ ξ ^ ((a + 1) * 2) := by ring
    _ ≤ 16 * k * C ^ 2 * d ^ 2 * (L * (A * v728589 W (σ ξ))) := by
        gcongr
        exact (w642148 ξ).trans (by gcongr)
    _ = d ^ 2 * M * v728589 W (σ ξ) := by ring
    _ ≤ v728589 W (σ ξ) := mul_le_of_le_one_left hpos.le w223204

end w439130.w705092.v776857
