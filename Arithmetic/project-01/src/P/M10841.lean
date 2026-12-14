import Mathlib

set_option autoImplicit false

noncomputable section
namespace w675311.w776185.w725849
open Filter Topology Complex Metric MeasureTheory BoundedContinuousFunction

theorem w253218 {n : ℕ} {R : ℝ} (hR : 0 < R) (θ : Fin n → ℝ) (j : Fin n) : ‖torusMap 0 (fun _ => R) θ j‖ = R := by
  simp [torusMap, abs_of_pos hR]

theorem w213473 {n : ℕ} (R : ℝ) : Continuous (torusMap (0 : Fin n → ℂ) fun _ => R) := by
  unfold torusMap
  fun_prop

theorem w316092 {n : ℕ} {R : ℝ} (hR : 0 < R) {f : (Fin n → ℂ) → ℂ}
    (hf : ∀ y, (∀ j, ‖y j‖ ≤ R) → DifferentiableAt ℂ f y) : Continuous fun θ => f (torusMap 0 (fun _ => R) θ) :=
  continuous_iff_continuousAt.2 fun θ => (hf _ fun j => (w253218 hR θ j).le).continuousAt.comp
    (w213473 R).continuousAt

theorem w840518 {R : ℝ} (hR : 0 < R) (n : ℕ) : ∀ (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ),
    (∀ y, (∀ j, ‖y j‖ ≤ R) → DifferentiableAt ℂ f y) → (∀ j, ‖z j‖ < R) →
    torusIntegral (fun y => (∏ j, (y j - z j)⁻¹) * f y) 0 (fun _ => R) = (2 * Real.pi * I) ^ n * f z := by
  induction n with
  | zero =>
    intro f z _ _
    rw [torusIntegral_dim0, Subsingleton.elim z 0]
    simp
  | succ n ih =>
    intro f z hf hz
    have hb : ∀ (x : ℂ) (y : Fin n → ℂ), ‖x‖ ≤ R → (∀ j, ‖y j‖ ≤ R) → DifferentiableAt ℂ f (Fin.cons x y) :=
      fun x y hx hy => hf _ fun j => by induction j using Fin.cases <;> simp [hx, hy]
    rw [torusIntegral_succ (Continuous.integrableOn_Icc ((continuous_finsetProd _ fun j _ =>
      (((continuous_apply j).comp (w213473 R)).sub continuous_const).inv₀ fun θ => sub_ne_zero.2 fun k =>
        (hz j).ne ((congrArg norm k).symm.trans (w253218 hR θ j))).mul (w316092 hR hf)))]
    rw [circleIntegral.integral_congr hR.le (g := fun x => (x - z 0)⁻¹ •
      ((2 * Real.pi * I) ^ n * f (Fin.cons x (Fin.tail z))))]
    · rw [DifferentiableOn.circleIntegral_sub_inv_smul (fun x hx => ?_) (by simpa using hz 0)]
      · rw [Fin.cons_self_tail, smul_eq_mul]
        ring
      · refine (DifferentiableAt.const_mul (DifferentiableAt.comp (g := f) x
          (hb _ _ (by simpa using hx) fun j => (hz _).le) (differentiableAt_pi.2 fun j => ?_)) _).differentiableWithinAt
        induction j using Fin.cases <;> simp
    · intro x hx
      have := ih (fun y => f (Fin.cons x y)) (Fin.tail z) (fun y hy => DifferentiableAt.comp (g := f) y
        (hb _ _ (le_of_eq (by simpa using hx)) hy) (differentiableAt_pi.2 fun j => by
          induction j using Fin.cases
          · simp
          · simpa using differentiableAt_apply _ y)) fun j => hz _
      dsimp only
      rw [← this]
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc, torusIntegral_const_mul,
        smul_eq_mul]
      rfl

theorem w453628 {n : ℕ} {R : ℝ} (hR : 0 < R) (f : (Fin n → ℂ) → ℂ)
    (hf : ∀ y, (∀ j, ‖y j‖ ≤ R) → DifferentiableAt ℂ f y) : AnalyticAt ℂ f 0 := by
  have t0 : ∀ (θ : Fin n → ℝ) j, torusMap 0 (fun _ => R) θ j ≠ 0 := fun θ j =>
    norm_pos_iff.1 ((w253218 hR θ j).symm ▸ hR)
  let v : Fin n → (Fin n → ℝ) →ᵇ ℂ := fun j => ofNormedAddCommGroup (fun θ => (torusMap 0 (fun _ => R) θ j)⁻¹)
    (((continuous_apply j).comp (w213473 R)).inv₀ fun θ => t0 θ j) R⁻¹ fun θ => by
      rw [norm_inv, w253218 hR]
  obtain ⟨w, hw⟩ : ∃ w : (Fin n → ℝ) → ℂ, w = fun θ => f (torusMap 0 (fun _ => R) θ) := ⟨_, rfl⟩
  let μ : Measure (Fin n → ℝ) := volume.restrict (Set.Icc 0 fun _ => 2 * Real.pi)
  have wi : Integrable w μ := hw ▸ (w316092 hR hf).integrableOn_Icc
  have gi : ∀ g : (Fin n → ℝ) →ᵇ ℂ, Integrable (fun θ => g θ * w θ) μ := fun g =>
    wi.bdd_mul g.continuous.aestronglyMeasurable (Eventually.of_forall g.norm_coe_le_norm)
  let L : ((Fin n → ℝ) →ᵇ ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun g => ∫ θ, g θ * w θ ∂μ
      map_add' := fun g h => by simp only [coe_add, Pi.add_apply, add_mul, integral_add (gi g) (gi h)]
      map_smul' := fun t g => by simp [mul_assoc, integral_const_mul] } (∫ θ, ‖w θ‖ ∂μ) fun g => by
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (wi.norm.mul_const _) (Eventually.of_forall fun θ => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm θ) (norm_nonneg _)
  have s1 : ∀ j, AnalyticAt ℂ (fun z : Fin n → ℂ => z j • v j) 0 := fun j =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt 0).smul analyticAt_const
  have w464246 : AnalyticAt ℂ (fun z : Fin n → ℂ => ((2 * Real.pi * I) ^ n)⁻¹ *
      L (∏ j, I • Ring.inverse (1 - z j • v j))) 0 :=
    analyticAt_const.fun_mul ((L.analyticAt _).comp (Finset.analyticAt_fun_prod _ fun j _ =>
      ((analyticAt_inverse_one_sub ℂ _).comp_of_eq (s1 j) (by simp)).fun_const_smul))
  refine w464246.congr ?_
  filter_upwards [ball_mem_nhds (0 : Fin n → ℂ) hR, eventually_all.2 fun j => (s1 j).continuousAt.norm.eventually
    (gt_mem_nhds (show _ < (1 : ℝ) by simp))] with z w456038 w475049
  have w303567 : ∀ j, ‖z j‖ < R := fun j => (norm_le_pi_norm z j).trans_lt (mem_ball_zero_iff.1 w456038)
  rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ two_pi_I_ne_zero), ← w840518 hR n f z hf w303567, torusIntegral]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [hw, smul_eq_mul, ← mul_assoc, ← Finset.prod_mul_distrib, BoundedContinuousFunction.prod_apply]
  refine congrArg (· * _) (Finset.prod_congr rfl fun j _ => ?_)
  have e : (1 - z j * (torusMap 0 (fun _ => R) θ j)⁻¹) * Ring.inverse (1 - z j • v j) θ = 1 :=
    congrArg (fun g : (Fin n → ℝ) →ᵇ ℂ => g θ) (Ring.mul_inverse_cancel _ (isUnit_one_sub_of_norm_lt_one (w475049 j)))
  have e1 : (R : ℂ) * exp (θ j * I) = torusMap 0 (fun _ => R) θ j := by simp [torusMap]
  have e2 : torusMap 0 (fun _ => R) θ j - z j ≠ 0 := sub_ne_zero.2 fun k =>
    (w303567 j).ne ((congrArg norm k).symm.trans (w253218 hR θ j))
  have w694113 := t0 θ j
  show I * Ring.inverse (1 - z j • v j) θ = _
  rw [e1, eq_inv_of_mul_eq_one_right e]
  field_simp

theorem w957481 {κ : Type} [Fintype κ] (f : (κ → ℂ) → ℂ) (D : Set (κ → ℂ)) (ho : IsOpen D) (hf : DifferentiableOn ℂ f D) :
    AnalyticOnNhd ℂ f D := by
  intro x hx
  obtain ⟨R, hR, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds hx)
  let e := Fintype.equivFin κ
  have a1 := w453628 hR (fun y => f fun k => x k + y (e k)) fun y hy => DifferentiableAt.comp (g := f) y
    (hf.differentiableAt (ho.mem_nhds (hb (by
      rw [mem_closedBall, dist_pi_le_iff hR.le]
      simpa using fun k => hy (e k))))) (by fun_prop)
  have a2 : AnalyticAt ℂ (fun (w : κ → ℂ) j => w (e.symm j) - x (e.symm j)) x := AnalyticAt.pi fun j =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (e.symm j)).analyticAt x).sub analyticAt_const
  simpa [Function.comp_def] using a1.comp_of_eq a2 (by funext j; simp)

end w675311.w776185.w725849
