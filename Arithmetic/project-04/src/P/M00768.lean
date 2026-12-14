import P.M23494

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194.w438592.w107505.w174926

open w439130.w772194 w439130.w772194.w438592.w107505.w216001

variable {n : ℕ}

theorem w069511 : ContDiff ℝ ∞ (fun v : v506607 n => w142498 v) := by
  unfold w142498
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ ℂ i)

theorem w180844 {Ω : Set (v506607 n)} {w : v506607 n → ℝ} (w976298 : IsOpen Ω)
    (hw : ContinuousOn w Ω) : w668776 Ω w := by
  refine ⟨hw.upperSemicontinuousOn, fun y hy => ⟨w y - 1, ?_⟩⟩
  exact ((hw.continuousAt (w976298.mem_nhds hy)).eventually (lt_mem_nhds (sub_one_lt (w y)))).mono
    fun z hz => hz.le

theorem w323918 (hP : w743135) {Ω : Set (v506607 n)} {w : v506607 n → ℝ} (w976298 : IsOpen Ω)
    (hw : ContDiffOn ℝ ∞ w Ω) (w052155 : ∀ y ∈ Ω, ∀ u, 0 ≤ w292380 w y u) : w735272 Ω w := by
  refine (hP n Ω w w976298 (w180844 w976298 hw.continuousOn)).1 ?_
  intro y hy ψ hψ hmax u
  have hwy : ContDiffAt ℝ 2 w y := (hw.contDiffAt (w976298.mem_nhds hy)).of_le (by simp)
  exact (w052155 y hy u).trans (w759261 hwy (hψ.contDiffAt.of_le (by simp)) hmax u)

theorem w442533 (hL : w566298) (y x u : v506607 n) : w292380 (fun z => w142498 (z - y)) x u = w142498 u := by
  have h := hL.2.1 (v506607 n) (v506607 n) w142498 (fun z => z - y) x u
    ((w069511 (n := n)).contDiffAt.of_le (by simp)) (analyticAt_id.sub analyticAt_const)
  have hd : fderiv ℂ (fun z : v506607 n => z - y) x = ContinuousLinearMap.id ℂ (v506607 n) := by
    rw [fderiv_sub_const, fderiv_fun_id]
  rw [hd] at h
  simpa [Function.comp_def, hL.2.2.2 n] using h

theorem w764778 (x u : v506607 n) : ‖star x ⬝ᵥ u‖ ^ 2 ≤ w142498 x * w142498 u := by
  have h1 : ‖star x ⬝ᵥ u‖ ≤ ∑ i, ‖x i‖ * ‖u i‖ := by
    unfold dotProduct
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have h3 : (∑ i, ‖x i‖ * ‖u i‖) ^ 2 ≤ w142498 x * w142498 u := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun i => ‖x i‖) (fun i => ‖u i‖)
    simpa [w142498] using this
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h3

theorem w255535 (hL : w566298) {ε : ℝ} (hε : 0 < ε) (x u : v506607 n) :
    0 ≤ w292380 (fun z => Real.log (w142498 z + ε ^ 2)) x u := by
  have hN : 0 ≤ w142498 x := Finset.sum_nonneg fun i _ => by positivity
  have hpos : 0 < w142498 x + ε ^ 2 := by positivity
  have hχ : ContDiffAt ℝ 2 (fun t : ℝ => Real.log (t + ε ^ 2)) (w142498 x) :=
    (Real.contDiffAt_log.mpr hpos.ne').comp (w142498 x) (contDiffAt_id.add contDiffAt_const)
  have h := hL.2.2.1 (v506607 n) (fun t : ℝ => Real.log (t + ε ^ 2)) w142498 x u
    ((w069511 (n := n)).contDiffAt.of_le (by simp)) hχ
  have w110546 : deriv (fun t : ℝ => Real.log (t + ε ^ 2)) = fun t => (t + ε ^ 2)⁻¹ := by
    funext t
    rw [deriv_comp_add_const, Real.deriv_log]
  have w469865 : deriv (deriv fun t : ℝ => Real.log (t + ε ^ 2)) (w142498 x) = -((w142498 x + ε ^ 2) ^ 2)⁻¹ := by
    rw [w110546, deriv_comp_add_const, deriv_inv]
  rw [show (fun z => Real.log (w142498 z + ε ^ 2)) = (fun t : ℝ => Real.log (t + ε ^ 2)) ∘ w142498 from rfl, h,
    w469865, w110546, (hL.2.2.2 n x u).1, (hL.2.2.2 n x u).2]
  have hcs := w764778 x u
  have hu : 0 ≤ w142498 u := Finset.sum_nonneg fun i _ => by positivity
  have key : w142498 x * w142498 u ≤ (w142498 x + ε ^ 2) * w142498 u := by nlinarith
  rw [neg_mul, ← sub_eq_add_neg, sub_nonneg]
  calc ((w142498 x + ε ^ 2) ^ 2)⁻¹ * ‖star x ⬝ᵥ u‖ ^ 2 ≤ ((w142498 x + ε ^ 2) ^ 2)⁻¹ * ((w142498 x + ε ^ 2) * w142498 u) :=
        mul_le_mul_of_nonneg_left (hcs.trans key) (by positivity)
    _ = (w142498 x + ε ^ 2)⁻¹ * w142498 u := by field_simp

theorem w310372 {f₁ f₂ : v506607 n → ℝ} {y : v506607 n} (h : f₁ =ᶠ[𝓝 y] f₂) (u : v506607 n) :
    w292380 f₁ y u = w292380 f₂ y u := by
  unfold w292380
  rw [h.fderiv.fderiv_eq]

private def w334654 : ℂ →L[ℂ] v506607 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ

theorem w278309 (hL : w566298) {w : ℂ} (hw : w ≠ 0) (c : ℂ) :
    w292380 (fun z : ℂ => Real.log (‖z‖ ^ 2)) w c = 0 := by
  set ι := w334654
  have hN : (fun z : ℂ => ‖z‖ ^ 2) = w142498 ∘ ι := by
    funext z
    simp [w142498, ι, w334654]
  have w052155 : w292380 (fun z : ℂ => ‖z‖ ^ 2) w c = ‖c‖ ^ 2 := by
    rw [hN, hL.2.1 ℂ (v506607 1) w142498 ι w c ((w069511 (n := 1)).contDiffAt.of_le (by simp))
      (ι.analyticAt w), ι.fderiv, (hL.2.2.2 1 (ι w) (ι c)).1]
    simp [w142498, ι, w334654]
  have hG : Differentiable ℝ (fun p : v506607 1 => (w142498 p : ℂ)) :=
    (ofRealCLM.contDiff.comp (w069511 (n := 1))).differentiable (by simp)
  have w450383 : v809484 (fun z : ℂ => ((‖z‖ ^ 2 : ℝ) : ℂ)) w c = star (ι w) ⬝ᵥ ι c := by
    rw [← (hL.2.2.2 1 (ι w) (ι c)).2]
    have hcomp : (fun z : ℂ => ((‖z‖ ^ 2 : ℝ) : ℂ)) = (fun p : v506607 1 => (w142498 p : ℂ)) ∘ (ι.restrictScalars ℝ) := by
      funext z
      simp [w142498, ι, w334654]
    unfold v809484
    rw [hcomp, fderiv_comp w (hG _) (ι.restrictScalars ℝ).differentiableAt, ContinuousLinearMap.fderiv]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      map_smul]
  have w107972 : ‖star (ι w) ⬝ᵥ ι c‖ ^ 2 = ‖w‖ ^ 2 * ‖c‖ ^ 2 := by
    simp [dotProduct, ι, w334654, mul_pow]
  have hpos : 0 < ‖w‖ ^ 2 := by positivity
  have h := hL.2.2.1 ℂ Real.log (fun z : ℂ => ‖z‖ ^ 2) w c ((contDiff_norm_sq ℂ).contDiffAt)
    (Real.contDiffAt_log.mpr hpos.ne')
  rw [show (fun z : ℂ => Real.log (‖z‖ ^ 2)) = Real.log ∘ (fun z : ℂ => ‖z‖ ^ 2) from rfl, h, w052155]
  rw [w450383, w107972, Real.deriv_log', deriv_inv]
  field_simp
  ring

theorem w828601 (hL : w566298) (hH : w316825) (hP : w743135) {Ω : Set (v506607 n)}
    (w976298 : IsOpen Ω) {h : v506607 n → ℂ} (hh : DifferentiableOn ℂ h Ω) {v : v506607 n → ℝ}
    (w573381 : ContDiffOn ℝ ∞ v Ω) {Λ : ℝ} (hΛ : ∀ x ∈ Ω, ∀ u, w292380 v x u ≤ Λ * w142498 u) (y : v506607 n) :
    w735272 Ω (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * w142498 (z - y))) := by
  have han : AnalyticOnNhd ℂ h Ω := ((hH n Ω w976298).1 h hh).1
  have w136683 : ContDiffOn ℝ ∞ h Ω := fun z hz =>
    ((han z hz).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  have w654061 : ContDiff ℝ ∞ (fun z : v506607 n => w142498 (z - y)) := w069511.comp (contDiff_id.sub contDiff_const)
  have hE : ContDiffOn ℝ ∞ (fun z => -v z + Λ * w142498 (z - y)) Ω :=
    w573381.neg.add (contDiffOn_const.mul w654061.contDiffOn)
  have hW : ContDiffOn ℝ ∞ (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * w142498 (z - y))) Ω :=
    ((contDiff_norm_sq ℂ).comp_contDiffOn w136683).mul (Real.contDiff_exp.comp_contDiffOn hE)
  refine w323918 hP w976298 hW fun z hz u => ?_
  have w815141 : Ω ∈ 𝓝 z := w976298.mem_nhds hz
  have w937041 : ContDiffAt ℝ 2 (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * w142498 (z - y))) z :=
    (hW.contDiffAt w815141).of_le (by simp)
  by_cases h0 : h z = 0
  · refine w103561 w937041 (Filter.Eventually.of_forall fun x => ?_) u
    dsimp only
    rw [h0, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    positivity
  · set f₁ : v506607 n → ℝ := fun x => Real.log (‖h x‖ ^ 2)
    set f₂ : v506607 n → ℝ := fun x => (-1) * v x
    set f₃ : v506607 n → ℝ := fun x => Λ * w142498 (x - y)
    have w827268 : ContDiffAt ℝ 2 h z := (w136683.contDiffAt w815141).of_le (by simp)
    have hpos : 0 < ‖h z‖ ^ 2 := by positivity
    have w205120 : ContDiffAt ℝ 2 (fun w : ℂ => Real.log (‖w‖ ^ 2)) (h z) :=
      (Real.contDiffAt_log.mpr hpos.ne').comp (h z) (contDiff_norm_sq ℂ).contDiffAt
    have h₁ : ContDiffAt ℝ 2 f₁ z := w205120.comp z w827268
    have w483633 : ContDiffAt ℝ 2 v z := (w573381.contDiffAt w815141).of_le (by simp)
    have h₂ : ContDiffAt ℝ 2 f₂ z := contDiffAt_const.mul w483633
    have h₃ : ContDiffAt ℝ 2 f₃ z := contDiffAt_const.mul (w654061.contDiffAt.of_le (by simp))
    have heq : (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * w142498 (z - y))) =ᶠ[𝓝 z]
        Real.exp ∘ (f₁ + (f₂ + f₃)) := by
      filter_upwards [(han z hz).continuousAt.eventually_ne h0] with x hx
      have hx2 : 0 < ‖h x‖ ^ 2 := by positivity
      simp only [Function.comp_apply, Pi.add_apply, f₁, f₂, f₃, Real.exp_add, Real.exp_log hx2]
      congr 2
      ring_nf
    rw [w310372 heq u, hL.2.2.1 (v506607 n) Real.exp (f₁ + (f₂ + f₃)) z u (h₁.add (h₂.add h₃)) Real.contDiff_exp.contDiffAt,
      Real.deriv_exp, Real.deriv_exp, w931118 (g := f₂ + f₃) h₁ (h₂.add h₃), w931118 h₂ h₃]
    have l₁ : w292380 f₁ z u = 0 := by
      rw [show f₁ = (fun w : ℂ => Real.log (‖w‖ ^ 2)) ∘ h from rfl,
        hL.2.1 (v506607 n) ℂ _ h z u w205120 (han z hz), w278309 hL h0]
    have l₂ : w292380 f₂ z u = -w292380 v z u := by
      rw [w217549 w483633]; ring
    have l₃ : w292380 f₃ z u = Λ * w142498 u := by
      rw [w217549 (w654061.contDiffAt.of_le (by simp)), w442533 hL]
    rw [l₁, l₂, l₃]
    have := hΛ z hz u
    have hex := Real.exp_pos ((f₁ + (f₂ + f₃)) z)
    have : 0 ≤ Real.exp ((f₁ + (f₂ + f₃)) z) * (0 + (-w292380 v z u + Λ * w142498 u)) :=
      mul_nonneg hex.le (by linarith)
    nlinarith [sq_nonneg ‖v809484 (fun x => (((f₁ + (f₂ + f₃)) x : ℝ) : ℂ)) z u‖]

end w439130.w772194.w438592.w107505.w174926
