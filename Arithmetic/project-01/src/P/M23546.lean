import Mathlib

noncomputable section

open Filter Topology Complex

namespace w675311.w776185.w492572
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {y : E}

theorem v485831 {f : E → ℂ} (h : ∀ᶠ z in 𝓝 y, DifferentiableAt ℂ f z) (n : f y ≠ 0) {a : ℕ} (a0 : 0 < a) {ζ : ℂ} (e : ζ ^ a = f y) :
    ∃ r : E → ℂ, r y = ζ ∧ (∀ᶠ z in 𝓝 y, DifferentiableAt ℂ r z) ∧ ∀ᶠ z in 𝓝 y, r z ^ a = f z := by
  have s : ∀ᶠ z in 𝓝 y, f z * (f y)⁻¹ ∈ slitPlane := (h.self_of_nhds.mul_const (f y)⁻¹).continuousAt.eventually
    (isOpen_slitPlane.mem_nhds (by simpa only [mul_inv_cancel₀ n] using one_mem_slitPlane))
  refine ⟨fun z => ζ * exp (log (f z * (f y)⁻¹) * (a : ℂ)⁻¹), by simp [mul_inv_cancel₀ n], ?_, ?_⟩
  · filter_upwards [h, s] with z p q using (((p.mul_const _).clog q).mul_const _).cexp.const_mul ζ
  · filter_upwards [s] with z q
    rw [mul_pow, ← exp_nat_mul, mul_comm (log _), mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 a0.ne'), exp_log (slitPlane_ne_zero q), e, mul_comm,
      inv_mul_cancel_right₀ n]

theorem w557112 {ι : Type} [Fintype ι] [DecidableEq ι] {A : E → Matrix ι ι ℂ} (h : ∀ i j, DifferentiableAt ℂ (fun z => A z i j) y) :
    DifferentiableAt ℂ (fun z => (A z).det) y := by
  simp only [Matrix.det_apply']
  fun_prop

theorem w197245 {n : ℕ} {τ : (Fin n → ℂ) → Fin n → ℂ} {y : Fin n → ℂ} (h : ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) τ y) (v : Fin n → ℂ) :
    DifferentiableAt ℂ (fun z => fderiv ℝ τ z v) y := by
  have h : ContDiffAt ℂ 2 τ y := h.of_le (WithTop.coe_le_coe.2 le_top)
  refine (((h.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply (differentiableAt_const v)).congr_of_eventuallyEq ?_
  filter_upwards [h.eventually (by simp)] with z p
  rw [((p.differentiableAt two_ne_zero).hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

theorem w708435 {M : Type} [TopologicalSpace M] [CompactSpace M] [ChartedSpace E M] {f : M → ℂ}
    (h : ∀ x, ∀ᶠ z in 𝓝 (chartAt E x x), DifferentiableAt ℂ (f ∘ (chartAt E x).symm) z) : IsLocallyConstant f := by
  have := ChartedSpace.locallyConnectedSpace E M
  have ev : ∀ x, ∀ᶠ x' in 𝓝 x, (f ∘ (chartAt E x).symm) (chartAt E x x') = f x' := fun x =>
    ((chartAt E x).eventually_left_inverse (mem_chart_source E x)).mono fun _ => congrArg f
  have w032096 : ∀ x : M, ContinuousAt (chartAt E x) x := fun x => (chartAt E x).continuousAt (mem_chart_source E x)
  have c : Continuous f := continuous_iff_continuousAt.2 fun x => ((h x).self_of_nhds.continuousAt.comp (w032096 x)).congr (ev x)
  refine .of_constant_on_preconnected_clopens fun U p o x m x' m' => ?_
  obtain ⟨q, hq, w382937⟩ := o.isClosed.isCompact.exists_isMaxOn ⟨x, m⟩ c.norm.continuousOn
  have : U ⊆ U ∩ {z | f z = f q} := p.subset_isClopen ⟨o.isClosed.inter (isClosed_eq c continuous_const), isOpen_iff_mem_nhds.2 fun z ⟨u, e⟩ => by
    have l : (chartAt E z).symm (chartAt E z z) = z := (chartAt E z).left_inv (mem_chart_source E z)
    have := eventually_eq_of_isLocalMax_norm (h z) (by
      filter_upwards [((chartAt E z).continuousAt_symm (mem_chart_target E z)).preimage_mem_nhds (by rw [l]; exact o.isOpen.mem_nhds u)] with w k
      exact (w382937 k).trans_eq (congrArg norm ((congrArg f l).trans e).symm))
    filter_upwards [o.isOpen.mem_nhds u, (w032096 z).eventually this, ev z] with w a b d using ⟨a, d.symm.trans (b.trans ((congrArg f l).trans e))⟩⟩ ⟨q, hq, hq, rfl⟩
  exact (this m').2.trans (this m).2.symm

end w675311.w776185.w492572
