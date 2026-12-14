import Mathlib
import P.M22227

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.GL.w071433

noncomputable section

open Filter Topology w211692.F

theorem w232222 (a b : ℂ) : w221971 (a + b) = w221971 a * w221971 b := by
  unfold w221971
  rw [mul_add, Complex.exp_add]

theorem w849857 : w221971 0 = 1 := by
  simp [w221971]

theorem w682405 (w : ℂ) : ‖w221971 w‖ = Real.exp (-(2 * Real.pi * w.im)) := by
  unfold w221971
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem w499181 {r p N : ℕ} (L : (Fin N → ℂ) →ₗ[ℂ] ℂ)
    (w579066 : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => L w.2.2) w579066 := by
  have h := ((LinearMap.toContinuousLinearMap L).comp
    ((ContinuousLinearMap.snd ℂ (Fin p → ℂ) (Fin N → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ))))).analyticAt w579066
  exact h

theorem w467605 {r p N : ℕ} (L : (Fin N → ℂ) →ₗ[ℂ] ℂ)
    (w579066 : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w221971 (L w.2.2)) w579066 := by
  show AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * L w.2.2)) w579066
  exact (analyticAt_const.mul (w499181 L w579066)).cexp'

theorem w017040 {r p N : ℕ} (i : Fin r)
    (w579066 : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w.1 i) w579066 := by
  have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) i).comp
    (ContinuousLinearMap.fst ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ)))).analyticAt w579066
  exact h

theorem w020111 {r p N : ℕ} (i : Fin p)
    (w579066 : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w.2.1 i) w579066 := by
  have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) i).comp
    ((ContinuousLinearMap.fst ℂ (Fin p → ℂ) (Fin N → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ))))).analyticAt w579066
  exact h

theorem w677217 (y a l b K C : ℝ) (hK : 0 ≤ K) (hl : l ≤ K)
    (hy : 1 + |C| + 2 * Real.pi * K ≤ y) (h : y ^ 2 < a + l + b) :
    -(2 * Real.pi * (a + b)) ≤ y * -C := by
  have hpi := Real.pi_gt_three
  have hy0 : 0 ≤ y := by linarith [abs_nonneg C, mul_nonneg (by linarith : (0:ℝ) ≤ 2 * Real.pi) hK]
  have hy1 : 1 ≤ y := by linarith [abs_nonneg C, mul_nonneg (by linarith : (0:ℝ) ≤ 2 * Real.pi) hK]
  have h1 : y * (1 + |C| + 2 * Real.pi * K) ≤ y * y := mul_le_mul_of_nonneg_left hy hy0
  have h2 : 2 * Real.pi * K ≤ y * (2 * Real.pi * K) :=
    le_mul_of_one_le_left (mul_nonneg (by linarith) hK) hy1
  have h3 : C * y ≤ |C| * y := mul_le_mul_of_nonneg_right (le_abs_self C) hy0
  have h4 : y * y ≤ 2 * Real.pi * (y * y) := le_mul_of_one_le_left (mul_self_nonneg y) (by linarith)
  have h5 : 2 * Real.pi * (y * y - K) ≤ 2 * Real.pi * (a + b) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  nlinarith

def w925815 {ℓ : ℕ} (w065344 : ℕ → ℂ) (κ' : Fin ℓ → ℚ) : w478944 ℓ where
  r := 0
  p := 1
  lam := fun _ _ => 0
  c := fun m _ => w221971 (w065344 m)
  κ := fun _ => κ'
  w427085 := fun _ _ => Complex.exp_ne_zero _
  w378891 := tendsto_const_nhds

def w858091 {ℓ : ℕ} (q0 : ℕ → ℂ) (qs : ℂ) (h : Tendsto q0 w947202 (𝓝 qs)) : w478944 ℓ where
  r := 1
  p := 0
  lam := fun m _ => q0 m - qs
  c := fun _ _ => 1
  κ := fun _ _ => 0
  w427085 := fun _ _ => one_ne_zero
  w378891 := tendsto_pi_nhds.mpr fun _ => by simpa using h.sub_const qs

theorem w776660 {N ℓ : ℕ} (T : ℕ → ℝ) (hT : w355979 T) (S : v623521 N ℓ) (hB : Base T S)
    (w065344 : ℕ → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) (κ' : Fin ℓ → ℚ) (φ : ℂ → ℂ)
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 1))
    (hI : w662836 S (fun m x => w435135 T m < (w065344 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i).im)) :
    w670009 T S (fun m x => φ (w221971 (w065344 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i))) := by
  refine ⟨w925815 w065344 κ', (fun w : (Fin 0 → ℂ) × (Fin 1 → ℂ) × (Fin N → ℂ) =>
    φ (w.2.1 0 * w221971 (L w.2.2))), ?_, ?_⟩
  · intro C
    obtain ⟨η, hη, w242119⟩ := hB
    have w463900 : Tendsto (fun m => Real.log (T m)) w947202 atTop :=
      Real.tendsto_log_atTop.comp hT.1
    filter_upwards [w242119, hI,
      w463900.eventually_ge_atTop (1 + |C| + 2 * Real.pi * ‖LinearMap.toContinuousLinearMap L‖)]
      with m w536209 hIm w169742
    intro x hx
    have w857782 : 1 ≤ T m := hT.2 m
    have w735590 : 0 < T m := by linarith
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg w735590.le _)]
    intro j
    simp only [w478944.v885041, w925815]
    rw [← w232222, w682405, Real.rpow_def_of_pos w735590, Real.exp_le_exp, Complex.add_im]
    have ht : ‖x.1‖ ≤ 1 :=
      (w536209 x hx).trans (Real.rpow_le_one_of_one_le_of_nonpos w857782 (by linarith))
    have w788170 : (L x.1).im ≤ ‖LinearMap.toContinuousLinearMap L‖ := by
      calc (L x.1).im ≤ |(L x.1).im| := le_abs_self _
        _ ≤ ‖L x.1‖ := Complex.abs_im_le_norm _
        _ = ‖(LinearMap.toContinuousLinearMap L) x.1‖ := rfl
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * ‖x.1‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * 1 := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
        _ = ‖LinearMap.toContinuousLinearMap L‖ := mul_one _
    have w930499 := hIm x hx
    rw [Complex.add_im, Complex.add_im] at w930499
    unfold w435135 at w930499
    exact w677217 _ _ _ _ _ _ (norm_nonneg _) w788170 w169742 w930499
  · refine ⟨?_, fun _ => 1, fun _ => one_ne_zero, ?_⟩
    · have h0 : (fun w : (Fin 0 → ℂ) × (Fin 1 → ℂ) × (Fin N → ℂ) =>
          w.2.1 0 * w221971 (L w.2.2)) 0 = 0 := by simp
      exact AnalyticAt.comp_of_eq (hφ 0 (Metric.mem_ball_self one_pos))
        ((w020111 0 0).mul (w467605 L 0)) h0
    · refine Filter.Eventually.of_forall fun m x _ => Filter.Eventually.of_forall fun y => ?_
      simp only [w478944.arg, w478944.v885041, w925815, one_mul]
      rw [w232222, w232222]
      ring_nf

theorem w593455 {N ℓ : ℕ} (T : ℕ → ℝ) (hT : w355979 T) (S : v623521 N ℓ)
    (w065344 : ℕ → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) (φ : ℂ → ℂ)
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 1))
    (hq : ∀ᶠ m in w947202, ‖w221971 (w065344 m)‖ ≤ 1 / 2) :
    w670009 T S (fun m x => φ (w221971 (w065344 m + L x.1 +
      ∑ i, (((0 : Fin ℓ → ℚ) i : ℚ) : ℂ) * x.2 i))) := by
  have w000881 : ∀ᶠ m in w947202, w221971 (w065344 m) ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
    filter_upwards [hq] with m hm
    simpa using hm
  obtain ⟨qs, hqs, hlim⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).ultrafilter_le_nhds
    (Ultrafilter.map (fun m => w221971 (w065344 m)) (hyperfilter ℕ))
    (by rw [Ultrafilter.coe_map]; exact Filter.le_principal_iff.mpr (Filter.mem_map.mpr w000881))
  have ht : Tendsto (fun m => w221971 (w065344 m)) w947202 (𝓝 qs) := by
    rw [Ultrafilter.coe_map] at hlim
    exact hlim
  have w230548 : qs ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall] at hqs
    rw [Metric.mem_ball]
    linarith
  refine ⟨w858091 (fun m => w221971 (w065344 m)) qs ht, (fun w : (Fin 1 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) =>
    φ ((qs + w.1 0) * w221971 (L w.2.2))), ?_, ?_⟩
  · intro C
    refine Filter.Eventually.of_forall fun m x _ => ?_
    have w735590 : 0 < T m := by linarith [hT.2 m]
    show ‖(w858091 (fun m => w221971 (w065344 m)) qs ht).v885041 m x.2‖ ≤ T m ^ (-C)
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg w735590.le _)]
    intro j
    exact j.elim0
  · refine ⟨?_, fun _ => 1, fun _ => one_ne_zero, ?_⟩
    · have h0 : (fun w : (Fin 1 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) =>
          (qs + w.1 0) * w221971 (L w.2.2)) 0 = qs := by simp [w849857]
      exact AnalyticAt.comp_of_eq (hφ qs w230548)
        ((analyticAt_const.add (w017040 0 0)).mul (w467605 L 0)) h0
    · refine Filter.Eventually.of_forall fun m x _ => Filter.Eventually.of_forall fun y => ?_
      simp only [w478944.arg, w858091, one_mul, Pi.zero_apply, Rat.cast_zero, zero_mul,
        Finset.sum_const_zero, add_zero, add_sub_cancel]
      rw [w232222]

end

end w211692.GL.w071433

namespace w211692.GL

open w211692.F

theorem w073917 : w211692.GL.w141807 := by
  intro N ℓ T hT S hB w065344 L κ' φ hφ h
  rcases h with ⟨hκ, hq⟩ | hI
  · subst hκ
    exact w071433.w593455 T hT S w065344 L φ hφ hq
  · exact w071433.w776660 T hT S hB w065344 L κ' φ hφ hI

end w211692.GL
