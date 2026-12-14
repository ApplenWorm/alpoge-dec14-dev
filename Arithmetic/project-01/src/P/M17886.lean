import P.M72681
import P.M62138

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate InnerProductSpace

namespace w439130.w772194.w316222

open v943182 w922196

variable {n : ℕ}

private lemma w298870 {E : Type*} [NormedAddCommGroup E] {Ω K : Set (v506607 n)}
    {f : v506607 n → E} (w976298 : IsOpen Ω) (hK : IsCompact K) (w099806 : K ⊆ Ω) (hf : ContinuousOn f Ω)
    (h0 : ∀ y ∉ K, f y = 0) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact hf.continuousAt (w976298.mem_nhds hy)
  · have w275887 : y ∉ K := fun h => hy (w099806 h)
    have : f =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds w275887] with z hz using h0 z hz
    exact continuousAt_const.congr this.symm

private lemma w982348 {E : Type*} [NormedAddCommGroup E] {Ω K : Set (v506607 n)}
    {f : v506607 n → E} (p : ENNReal) (w976298 : IsOpen Ω) (hK : IsCompact K) (w099806 : K ⊆ Ω)
    (hf : ContinuousOn f Ω) (h0 : ∀ y ∉ K, f y = 0) : MemLp f p volume :=
  (w298870 w976298 hK w099806 hf h0).memLp_of_hasCompactSupport (HasCompactSupport.intro hK h0)

private lemma w556160 {Ω : Set (v506607 n)} (w976298 : IsOpen Ω) {g : v506607 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (v : v506607 n) : ContinuousOn (fun y => w117638 g y v) Ω := by
  have h := hg.continuousOn_fderiv_of_isOpen w976298 (by simp)
  unfold w117638
  fun_prop

private lemma w904133 {Ω : Set (v506607 n)} (w976298 : IsOpen Ω) {g : v506607 n → ℂ}
    (hg : ContDiffOn ℝ ∞ g Ω) (v : v506607 n) : ContinuousOn (fun y => v809484 g y v) Ω := by
  have h := hg.continuousOn_fderiv_of_isOpen w976298 (by simp)
  unfold v809484
  fun_prop


private lemma w822800 {θ : v506607 n → ℂ} (y : v506607 n) (hy : y ∉ tsupport θ) (v : v506607 n) :
    w117638 θ y v = 0 := by
  have : fderiv ℝ θ y = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hy
  simp [w117638, this]

private lemma w898220 {θ : v506607 n → ℂ} (y : v506607 n) (hy : y ∉ tsupport θ) (v : v506607 n) :
    v809484 θ y v = 0 := by
  have : fderiv ℝ θ y = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hy
  simp [v809484, this]

private lemma w620824 (x : ℝ) (z : ℂ) :
    ‖(Real.exp (x / 2) : ℂ) * z‖ ^ 2 = Real.exp x * ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

private lemma w713270 (x : ℝ) :
    (Real.exp (x / 2) : ℂ) * (Real.exp (-x / 2) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.exp_add, show x / 2 + -x / 2 = 0 by ring, Real.exp_zero,
    Complex.ofReal_one]

private lemma w374465 (x : ℝ) :
    (Real.exp (-x / 2) : ℂ) * (Real.exp (x / 2) : ℂ) = 1 := by
  rw [mul_comm, w713270]

private lemma w227336 {μ : Measure (v506607 n)} {f : v506607 n → EuclideanSpace ℂ (Fin n)}
    (hf : AEStronglyMeasurable f μ) (h : ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂μ < ⊤) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq_norm hf).2
    ⟨hf.norm.pow 2, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => by positivity)).2 h⟩

private lemma w078526 {μ : Measure (v506607 n)} (X : Lp (EuclideanSpace ℂ (Fin n)) 2 μ) :
    ∫⁻ y, ENNReal.ofReal (‖(X : v506607 n → EuclideanSpace ℂ (Fin n)) y‖ ^ 2) ∂μ < ⊤ := by
  have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable X)).1 (Lp.memLp X)
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => by positivity)).1 h.2

private lemma w766241 (g : v506607 n → ℂ) (y u v : v506607 n) : w117638 g y (u + v) = w117638 g y u + w117638 g y v := by
  simp only [w117638, smul_add, map_add]
  ring

private lemma w888775 (g : v506607 n → ℂ) (y : v506607 n) (c : ℂ) (v : v506607 n) :
    w117638 g y (c • v) = conj c * w117638 g y v := by
  have key : ∀ w : v506607 n, c • w = c.re • w + c.im • (I • w) := by
    intro w
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  have hI : I • (c • v) = c.re • (I • v) - c.im • v := by
    rw [smul_comm, key (I • v), smul_smul, I_mul_I, neg_one_smul]
    simp only [smul_neg]
    abel
  simp only [w117638]
  rw [hI, key v]
  simp only [map_add, map_sub, map_smul, Complex.real_smul]
  rw [show conj c = (c.re : ℂ) - c.im * I from by apply Complex.ext <;> simp]
  ring_nf
  rw [I_sq]
  ring

private lemma w518322 (g : v506607 n → ℂ) (y : v506607 n) : w117638 g y 0 = 0 := by
  simp [w117638]

private lemma w561385 (g : v506607 n → ℂ) (y v : v506607 n) :
    w117638 g y v = ∑ i, conj (v i) * w117638 g y (w984732 i) := by
  have w573381 : v = ∑ i, v i • w984732 i := by
    ext j
    simp [w984732, Pi.single_apply, Finset.sum_apply]
  have hsum : ∀ s : Finset (Fin n), w117638 g y (∑ i ∈ s, v i • w984732 i) = ∑ i ∈ s, conj (v i) * w117638 g y (w984732 i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [w518322]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, w766241, w888775, ih]
  conv_lhs => rw [w573381]
  exact hsum _

set_option maxHeartbeats 800000 in
theorem w669609 (hW : w095509) {Ω : Set (v506607 n)} (w976298 : IsOpen Ω)
    {g : v506607 n → ℂ} {F φ₀ φ ψ : v506607 n → ℝ} (hD : w557413 Ω g F φ₀) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (w052155 : ∀ y ∈ Ω, ∀ v, w292380 φ₀ y v + 2 * w142498 (fun j => v809484 (fun z => (ψ z : ℂ)) y (w984732 j)) * w142498 v ≤
      w292380 φ y v)
    (η : ℕ → v506607 n → ℝ) (b : ℝ) (hη : ∀ k, w553128 Ω fun z => (η k z : ℂ))
    (w402930 : ∀ k z, η k z ∈ Icc (0 : ℝ) 1)
    (w237852 : ∀ y ∈ Ω, (∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ b * Real.exp (ψ y)) ∧
      ∃ k₀, ∀ᶠ z in 𝓝 y, ∀ k ≥ k₀, η k z = 1)
    (hf : v296260 Ω (fun y => w142498 fun j => w117638 g y (w984732 j)) (φ - ψ) < ⊤)
    (hM : v296260 Ω F (φ - 2 • ψ) < ⊤) (θ : Fin n → v506607 n → ℂ) (hθ : ∀ j, w553128 Ω (θ j)) :
    ‖∑ j, ∫ y, w117638 g y (w984732 j) * θ j y‖ ^ 2 ≤ 2 * (v296260 Ω F (φ - 2 • ψ)).toReal *
      ∫ y in Ω, ‖∑ j, w117638 (θ j) y (w984732 j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y) := by
  classical
  have w605668 : MeasurableSet Ω := w976298.measurableSet
  obtain ⟨hgs, w835066, hFc, w184031⟩ := hD
  set w₂ : v506607 n → ℝ := fun y => φ y - ψ y with w621982
  have hw₂ : ContinuousOn w₂ Ω := hφ.continuousOn.sub hψ.continuousOn
  set K : Set (v506607 n) := ⋃ j, tsupport (θ j) with w423438
  have hK : IsCompact K := isCompact_iUnion fun j => (hθ j).2.1
  have w099806 : K ⊆ Ω := iUnion_subset fun j => (hθ j).2.2
  let vec : (Fin n → ℂ) → EuclideanSpace ℂ (Fin n) := WithLp.toLp 2
  set w600593 : v506607 n → EuclideanSpace ℂ (Fin n) :=
    fun y => vec fun i => (Real.exp (-(w₂ y) / 2) : ℂ) * w117638 g y (w984732 i) with w661555
  have w480025 : ContinuousOn w600593 Ω := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    exact (Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (hw₂.neg.div_const 2))).mul (w556160 w976298 hgs _)
  have hfv : MemLp w600593 2 (volume.restrict Ω) := by
    refine w227336 (w480025.aestronglyMeasurable w605668) ?_
    refine lt_of_eq_of_lt (setLIntegral_congr_fun w605668 fun y _ => ?_) hf
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    unfold w142498
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w661555, vec, PiLp.toLp_apply, Pi.sub_apply]
    rw [w620824, mul_comm]
  set w443598 : Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) := hfv.toLp w600593 with w048916
  set w691979 : v506607 n → EuclideanSpace ℂ (Fin n) :=
    fun y => vec fun i => -((Real.exp (w₂ y / 2) : ℂ) * conj (θ i y)) with w289189
  have hav : MemLp w691979 2 (volume.restrict Ω) := by
    refine (w982348 2 w976298 hK w099806 ?_ ?_).restrict Ω
    · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
      exact ((Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.div_const 2))).mul
        (Complex.continuous_conj.comp (hθ i).1.continuous).continuousOn).neg
    · intro y hy
      have : ∀ i, θ i y = 0 := fun i => image_eq_zero_of_notMem_tsupport
        (fun h => hy (mem_iUnion.2 ⟨i, h⟩))
      ext i
      simp [w289189, vec, this]
  set A : Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) := hav.toLp w691979 with w948971
  set w269440 : {ϑ : v506607 n → ℂ // w553128 Ω ϑ} × Fin n × Fin n → v506607 n → EuclideanSpace ℂ (Fin n) :=
    fun p y => vec fun i => (Real.exp (w₂ y / 2) : ℂ) *
      ((if i = p.2.2 then conj (w117638 p.1.1 y (w984732 p.2.1)) else 0) -
        (if i = p.2.1 then conj (w117638 p.1.1 y (w984732 p.2.2)) else 0)) with w590944
  have w672845 : ∀ p, MemLp (w269440 p) 2 (volume.restrict Ω) := by
    intro p
    refine (w982348 2 w976298 p.1.2.2.1 p.1.2.2.2 ?_ ?_).restrict Ω
    · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
      have h1 := (w556160 isOpen_univ p.1.2.1.contDiffOn (w984732 p.2.1)).mono (subset_univ Ω)
      have h2 := (w556160 isOpen_univ p.1.2.1.contDiffOn (w984732 p.2.2)).mono (subset_univ Ω)
      refine (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.div_const 2))).mul ?_
      split_ifs
      · exact (Complex.continuous_conj.comp_continuousOn h1).sub (Complex.continuous_conj.comp_continuousOn h2)
      · exact (Complex.continuous_conj.comp_continuousOn h1).sub continuousOn_const
      · exact continuousOn_const.sub (Complex.continuous_conj.comp_continuousOn h2)
      · exact continuousOn_const.sub continuousOn_const
    · intro y hy
      ext i
      simp [w590944, vec, w822800 y hy]
  set D : {ϑ : v506607 n → ℂ // w553128 Ω ϑ} × Fin n × Fin n → Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) :=
    fun p => (w672845 p).toLp (w269440 p) with w134855
  set Z : Submodule ℂ (Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω)) :=
    (Submodule.span ℂ (Set.range D))ᗮ with w508491
  have w751761 : ∀ X, (∀ p, ⟪D p, X⟫_ℂ = 0) → X ∈ Z := by
    intro X hX
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨p, rfl⟩ := hx; exact hX p
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  have w229049 : ∀ p X, ⟪D p, X⟫_ℂ = ∫ y in Ω, (Real.exp (w₂ y / 2) : ℂ) *
      (w117638 p.1.1 y (w984732 p.2.1) * (X : v506607 n → EuclideanSpace ℂ (Fin n)) y p.2.2 -
        w117638 p.1.1 y (w984732 p.2.2) * (X : v506607 n → EuclideanSpace ℂ (Fin n)) y p.2.1) := by
    intro p X
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(w672845 p).coeFn_toLp] with y hy
    simp only [w134855]
    rw [hy, PiLp.inner_apply]
    simp only [w590944, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, map_sub, Complex.conj_ofReal,
      apply_ite (starRingEnd ℂ), map_zero, Complex.conj_conj]
    simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  set bv : {ϑ : v506607 n → ℂ // w553128 Ω ϑ} → v506607 n → EuclideanSpace ℂ (Fin n) :=
    fun ϑ y => vec fun i => (Real.exp (-(w₂ y) / 2) : ℂ) * conj (v809484 ϑ.1 y (w984732 i)) with w150244
  have hbv : ∀ ϑ, MemLp (bv ϑ) 2 (volume.restrict Ω) := by
    intro ϑ
    refine (w982348 2 w976298 ϑ.2.2.1 ϑ.2.2.2 ?_ ?_).restrict Ω
    · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
      exact (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.neg.div_const 2))).mul
        (Complex.continuous_conj.comp_continuousOn
          ((w904133 isOpen_univ ϑ.2.1.contDiffOn _).mono (subset_univ Ω)))
    · intro y hy
      ext i
      simp [w150244, vec, w898220 y hy]
  set B : {ϑ : v506607 n → ℂ // w553128 Ω ϑ} → Lp (EuclideanSpace ℂ (Fin n)) 2 (volume.restrict Ω) :=
    fun ϑ => (hbv ϑ).toLp (bv ϑ) with w332491
  have w092492 : w443598 ∈ Z := by
    refine w751761 w443598 fun p => ?_
    rw [w229049]
    have w370961 := p.1.2
    calc _ = ∫ y in Ω, (w117638 g y (w984732 p.2.2) * w117638 p.1.1 y (w984732 p.2.1) -
          w117638 g y (w984732 p.2.1) * w117638 p.1.1 y (w984732 p.2.2)) := by
          refine integral_congr_ae ?_
          filter_upwards [hfv.coeFn_toLp] with y hy
          simp only [w048916]
          rw [hy]
          simp only [w661555, vec, PiLp.toLp_apply]
          linear_combination (w117638 p.1.1 y (w984732 p.2.1) * w117638 g y (w984732 p.2.2) -
            w117638 p.1.1 y (w984732 p.2.2) * w117638 g y (w984732 p.2.1)) * w713270 (w₂ y)
      _ = 0 := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
          · exact w660029 w976298 hgs w370961 _ _
          · intro y hy
            rw [w822800 y (fun h => hy (w370961.2.2 h)), w822800 y (fun h => hy (w370961.2.2 h))]
            ring
  have hc : ∀ (ϑ : {ϑ : v506607 n → ℂ // w553128 Ω ϑ}) y v,
      conj (v809484 ϑ.1 y v) = w117638 (fun z => conj (ϑ.1 z)) y v := by
    intro ϑ y v
    have := w593499 (θ := fun z => conj (ϑ.1 z)) (y := y)
      ((w095347 ϑ.2).1.differentiable (by simp) y) v
    simp only [Complex.conj_conj] at this
    rw [this, Complex.conj_conj]
  have w182151 : ∀ ϑ, B ϑ ∈ Z := by
    intro ϑ
    refine w751761 (B ϑ) fun p => ?_
    rw [w229049]
    calc _ = ∫ y in Ω, (w117638 (fun z => conj (ϑ.1 z)) y (w984732 p.2.2) * w117638 p.1.1 y (w984732 p.2.1) -
          w117638 (fun z => conj (ϑ.1 z)) y (w984732 p.2.1) * w117638 p.1.1 y (w984732 p.2.2)) := by
          refine integral_congr_ae ?_
          filter_upwards [(hbv ϑ).coeFn_toLp] with y hy
          simp only [w332491]
          rw [hy]
          simp only [w150244, vec, PiLp.toLp_apply]
          rw [← hc, ← hc]
          linear_combination (w117638 p.1.1 y (w984732 p.2.1) * conj (v809484 ϑ.1 y (w984732 p.2.2)) -
            w117638 p.1.1 y (w984732 p.2.2) * conj (v809484 ϑ.1 y (w984732 p.2.1))) * w713270 (w₂ y)
      _ = 0 := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
          · exact w660029 w976298 (w095347 ϑ.2).1.contDiffOn p.1.2 _ _
          · intro y hy
            rw [w822800 y (fun h => hy (p.1.2.2.2 h)), w822800 y (fun h => hy (p.1.2.2.2 h))]
            ring
  set A' := Z.starProjection A with w518302
  have w328802 : A' ∈ Z := Z.starProjection_apply_mem A
  have w576170 : A - A' ∈ Zᗮ := Z.sub_starProjection_mem_orthogonal A
  have hA1 : ⟪w443598, A⟫_ℂ = ⟪w443598, A'⟫_ℂ := by
    have := Z.inner_right_of_mem_orthogonal w092492 w576170
    rwa [inner_sub_right, sub_eq_zero] at this
  have hA2 : ∀ ϑ, ⟪B ϑ, A⟫_ℂ = ⟪B ϑ, A'⟫_ℂ := fun ϑ => by
    have := Z.inner_right_of_mem_orthogonal (w182151 ϑ) w576170
    rwa [inner_sub_right, sub_eq_zero] at this
  set α' : v506607 n → v506607 n :=
    fun y i => (Real.exp (w₂ y / 2) : ℂ) * (A' : v506607 n → EuclideanSpace ℂ (Fin n)) y i with w617813
  set t : v506607 n → ℂ := fun y => (Real.exp (φ y - 2 * ψ y) : ℂ) * ∑ j, conj (w117638 (θ j) y (w984732 j))
    with w709570
  have hα : AEStronglyMeasurable α' (volume.restrict Ω) := by
    have h1 : AEStronglyMeasurable (fun y => (Real.exp (w₂ y / 2) : ℂ)) (volume.restrict Ω) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (hw₂.div_const 2))).aestronglyMeasurable w605668
    have h2 : AEStronglyMeasurable (fun y => WithLp.ofLp ((A' : v506607 n → EuclideanSpace ℂ (Fin n)) y))
        (volume.restrict Ω) :=
      (PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable A')
    exact h1.smul h2
  have w150875 : v296260 Ω (fun y => w142498 (α' y)) (φ - ψ) < ⊤ := by
    refine lt_of_eq_of_lt (setLIntegral_congr_fun w605668 fun y _ => ?_) (w078526 A')
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    unfold w142498
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w617813, Pi.sub_apply]
    rw [w620824, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    simp [w621982]
  have w644369 : ∀ j, ContinuousOn (fun y => w117638 (θ j) y (w984732 j)) Ω := fun j =>
    (w556160 isOpen_univ (hθ j).1.contDiffOn _).mono (subset_univ _)
  have hφ₁ : ContinuousOn (fun y => φ y - 2 * ψ y) Ω :=
    hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)
  have ht : AEStronglyMeasurable t (volume.restrict Ω) := by
    refine ContinuousOn.aestronglyMeasurable ?_ w605668
    exact (Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ₁)).mul
      (continuousOn_finsetSum _ fun j _ => Complex.continuous_conj.comp_continuousOn (w644369 j))
  set R : ℝ := ∫ y in Ω, ‖∑ j, w117638 (θ j) y (w984732 j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y) with w726349
  have w384496 : IntegrableOn (fun y => ‖∑ j, w117638 (θ j) y (w984732 j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y)) Ω := by
    refine (memLp_one_iff_integrable.1 (w982348 1 w976298 hK w099806 ?_ ?_)).integrableOn
    · exact ((continuous_norm.comp_continuousOn (continuousOn_finsetSum _ fun j _ => w644369 j)).pow 2).mul
        (Real.continuous_exp.comp_continuousOn hφ₁)
    · intro y hy
      have : ∀ j, w117638 (θ j) y (w984732 j) = 0 := fun j =>
        w822800 y (fun h => hy (mem_iUnion.2 ⟨j, h⟩)) _
      simp [this]
  have w733085 : v296260 Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ) = ENNReal.ofReal R := by
    rw [w726349, ofReal_integral_eq_lintegral_ofReal w384496 (ae_of_all _ fun y => by positivity)]
    refine setLIntegral_congr_fun w605668 fun y _ => ?_
    congr 1
    simp only [w709570]
    rw [← map_sum, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    simp only [Pi.sub_apply, nsmul_eq_mul, Nat.cast_ofNat]
    have e : Real.exp (φ y - 2 * ψ y) ^ 2 * Real.exp (-(φ y - 2 * ψ y)) = Real.exp (φ y - 2 * ψ y) := by
      rw [sq, mul_assoc, ← Real.exp_add]
      simp
    linear_combination (‖∑ j, w117638 (θ j) y (w984732 j)‖ ^ 2) * e
  have hT : ∀ ϑ, w553128 Ω ϑ → ∫ y in Ω, (∑ j, α' y j * v809484 ϑ y (w984732 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
      ∫ y in Ω, t y * ϑ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) := by
    intro ϑ w370961
    have ha : ∫ y in Ω, (∑ j, α' y j * v809484 ϑ y (w984732 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
        ⟪B ⟨ϑ, w370961⟩, A'⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hbv ⟨ϑ, w370961⟩).coeFn_toLp] with y hy
      simp only [w332491]
      rw [hy, PiLp.inner_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [w150244, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
        Complex.conj_conj, w617813]
      have e1 : w₂ y / 2 + -(φ y - ψ y) = -(w₂ y) / 2 := by simp only [w621982]; ring
      have e : (Real.exp (w₂ y / 2) : ℂ) * (Real.exp (-(φ y - ψ y)) : ℂ) = (Real.exp (-(w₂ y) / 2) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, e1]
      linear_combination ((A' : v506607 n → EuclideanSpace ℂ (Fin n)) y i * v809484 ϑ y (w984732 i)) * e
    have hc' : ⟪B ⟨ϑ, w370961⟩, A⟫_ℂ = ∫ y in Ω, -∑ i, conj (θ i y) * v809484 ϑ y (w984732 i) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hbv ⟨ϑ, w370961⟩).coeFn_toLp, hav.coeFn_toLp] with y hy hy'
      simp only [w332491, w948971]
      rw [hy, hy', PiLp.inner_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [w150244, w289189, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
        Complex.conj_conj]
      linear_combination (-(conj (θ i y)) * v809484 ϑ y (w984732 i)) * w374465 (w₂ y)
    have w522375 : ∀ i, Integrable (fun y => conj (θ i y) * v809484 ϑ y (w984732 i)) := fun i => by
      refine memLp_one_iff_integrable.1 (w982348 1 w976298 (hθ i).2.1 (hθ i).2.2 ?_ ?_)
      · exact ((Complex.continuous_conj.comp (hθ i).1.continuous).mul
          (continuousOn_univ.1 (w904133 isOpen_univ w370961.1.contDiffOn _))).continuousOn
      · intro y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
    have w248352 : ∀ i, Integrable (fun y => conj (w117638 (θ i) y (w984732 i)) * ϑ y) := fun i => by
      refine memLp_one_iff_integrable.1 (w982348 1 w976298 (hθ i).2.1 (hθ i).2.2 ?_ ?_)
      · exact ((Complex.continuous_conj.comp
          (continuousOn_univ.1 (w556160 isOpen_univ (hθ i).1.contDiffOn _))).mul
          w370961.1.continuous).continuousOn
      · intro y hy
        simp [w822800 y hy]
    have w182245 : ∀ i, ∫ y, conj (θ i y) * v809484 ϑ y (w984732 i) = -∫ y, conj (w117638 (θ i) y (w984732 i)) * ϑ y :=
      fun i => by
        rw [w704808 w976298 ((w095347 (hθ i)).1.of_le (by simp)).contDiffOn w370961 (w984732 i)]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only
        rw [w593499 ((hθ i).1.differentiable (by simp) y)]
    calc _ = ⟪B ⟨ϑ, w370961⟩, A'⟫_ℂ := ha
      _ = ⟪B ⟨ϑ, w370961⟩, A⟫_ℂ := (hA2 _).symm
      _ = ∫ y in Ω, -∑ i, conj (θ i y) * v809484 ϑ y (w984732 i) := hc'
      _ = ∫ y, -∑ i, conj (θ i y) * v809484 ϑ y (w984732 i) := by
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
          have : ∀ i, θ i y = 0 := fun i =>
            image_eq_zero_of_notMem_tsupport (fun h => hy ((hθ i).2.2 h))
          simp [this]
      _ = ∑ i, ∫ y, conj (w117638 (θ i) y (w984732 i)) * ϑ y := by
          rw [integral_neg, integral_finsetSum _ fun i _ => w522375 i]
          simp only [w182245, Finset.sum_neg_distrib, neg_neg]
      _ = ∫ y, ∑ i, conj (w117638 (θ i) y (w984732 i)) * ϑ y :=
          (integral_finsetSum _ fun i _ => w248352 i).symm
      _ = ∫ y in Ω, ∑ i, conj (w117638 (θ i) y (w984732 i)) * ϑ y := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
          simp [image_eq_zero_of_notMem_tsupport (fun h => hy (w370961.2.2 h))]
      _ = _ := by
          refine setIntegral_congr_fun w605668 fun y _ => ?_
          simp only [w709570]
          have e : (Real.exp (φ y - 2 * ψ y) : ℂ) * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, ← Real.exp_add]
            simp
          rw [← Finset.sum_mul]
          linear_combination (-((∑ i, conj (w117638 (θ i) y (w984732 i))) * ϑ y)) * e
  have hS : ∀ ϑ, w553128 Ω ϑ → ∀ j k, ∫ y in Ω, (α' y k * w117638 ϑ y (w984732 j) - α' y j * w117638 ϑ y (w984732 k)) = 0 := by
    intro ϑ w370961 j k
    have h0 : ⟪D (⟨ϑ, w370961⟩, j, k), A'⟫_ℂ = 0 :=
      (Submodule.span ℂ (Set.range D)).inner_right_of_mem_orthogonal
        (Submodule.subset_span ⟨(⟨ϑ, w370961⟩, j, k), rfl⟩) w328802
    rw [w229049] at h0
    rw [← h0]
    congr 1
    ext y
    simp only [w617813]
    ring
  have hL := w140167 hW w976298 w835066 (fun y hy v => (w184031 y hy).2 v |>.1) hφ hψ w052155 η b hη w402930 w237852 α' t
    hα ht w150875 (w733085 ▸ ENNReal.ofReal_lt_top) hT hS
  have w806867 : ∀ i, Integrable (fun y => w117638 g y (w984732 i) * θ i y) := fun i => by
    refine memLp_one_iff_integrable.1 (w982348 1 w976298 (hθ i).2.1 (hθ i).2.2 ?_ ?_)
    · exact (w556160 w976298 hgs _).mul (hθ i).1.continuous.continuousOn
    · intro y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  have w115471 : ‖∑ j, ∫ y, w117638 g y (w984732 j) * θ j y‖ = ‖⟪w443598, A⟫_ℂ‖ := by
    have h : ⟪w443598, A⟫_ℂ = -conj (∑ j, ∫ y, w117638 g y (w984732 j) * θ j y) := by
      calc ⟪w443598, A⟫_ℂ = ∫ y in Ω, -conj (∑ j, w117638 g y (w984732 j) * θ j y) := by
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hfv.coeFn_toLp, hav.coeFn_toLp] with y hy hy'
            simp only [w048916, w948971]
            rw [hy, hy', PiLp.inner_apply, map_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [w661555, w289189, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul,
              Complex.conj_ofReal]
            linear_combination (-(conj (w117638 g y (w984732 i)) * conj (θ i y))) *
              w374465 (w₂ y)
        _ = ∫ y, -conj (∑ j, w117638 g y (w984732 j) * θ j y) := by
            refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
            have : ∀ i, θ i y = 0 := fun i =>
              image_eq_zero_of_notMem_tsupport (fun h => hy ((hθ i).2.2 h))
            simp [this]
        _ = _ := by rw [integral_neg, integral_conj, integral_finsetSum _ fun i _ => w806867 i]
    rw [h, norm_neg, Complex.norm_conj]
  have w496678 : ‖⟪w443598, A'⟫_ℂ‖ₑ ^ 2 ≤ v296260 Ω F (φ - 2 • ψ) *
      ∫⁻ y in Ω, ENNReal.ofReal (w292380 φ₀ y (α' y) * Real.exp (-φ y)) := by
    set a : v506607 n → ℝ := fun y => F y * Real.exp (-(φ y - 2 * ψ y)) with w692773
    set c : v506607 n → ℝ := fun y => w292380 φ₀ y (α' y) * Real.exp (-φ y) with w839225
    have w167635 : ∀ᵐ y ∂(volume.restrict Ω), ‖⟪(w443598 : v506607 n → EuclideanSpace ℂ (Fin n)) y,
        (A' : v506607 n → EuclideanSpace ℂ (Fin n)) y⟫_ℂ‖ₑ ≤
        ENNReal.ofReal (Real.sqrt (a y)) * ENNReal.ofReal (Real.sqrt (c y)) := by
      filter_upwards [hfv.coeFn_toLp, ae_restrict_mem w605668] with y hy w635256
      simp only [w048916]
      rw [hy, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have w181723 : ∀ i, (A' : v506607 n → EuclideanSpace ℂ (Fin n)) y i =
          (Real.exp (-(w₂ y) / 2) : ℂ) * α' y i := by
        intro i
        simp only [w617813]
        rw [← mul_assoc, w374465, one_mul]
      have hinner : ⟪w600593 y, (A' : v506607 n → EuclideanSpace ℂ (Fin n)) y⟫_ℂ =
          (Real.exp (-(w₂ y)) : ℂ) * conj (w117638 g y (α' y)) := by
        rw [PiLp.inner_apply, w561385, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [w661555, vec, PiLp.toLp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
          Complex.conj_conj, w181723]
        have e : (Real.exp (-(w₂ y) / 2) : ℂ) * (Real.exp (-(w₂ y) / 2) : ℂ) = (Real.exp (-(w₂ y)) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Real.exp_add]
          congr 2
          ring
        linear_combination (conj (w117638 g y (w984732 i)) * α' y i) * e
      rw [hinner, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      obtain ⟨hF0, w273725⟩ := w184031 y w635256
      obtain ⟨w308160, hdb⟩ := w273725 (α' y)
      have h1 : ‖w117638 g y (α' y)‖ ≤ Real.sqrt (F y * w292380 φ₀ y (α' y)) := Real.le_sqrt_of_sq_le hdb
      have hex : Real.exp (-(φ y - 2 * ψ y)) * Real.exp (-φ y) = Real.exp (-(w₂ y)) ^ 2 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        simp only [w621982]
        ring
      have hac : a y * c y = (F y * w292380 φ₀ y (α' y)) * Real.exp (-(w₂ y)) ^ 2 := by
        simp only [w692773, w839225]
        linear_combination (F y * w292380 φ₀ y (α' y)) * hex
      rw [← Real.sqrt_mul (mul_nonneg hF0 (Real.exp_pos _).le), hac,
        Real.sqrt_mul (mul_nonneg hF0 w308160), Real.sqrt_sq (Real.exp_pos _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have w354342 : ∀ u : v506607 n → ℝ, ContinuousOn u Ω →
        AEStronglyMeasurable (fun y => Real.exp (u y)) (volume.restrict Ω) := fun u hu =>
      (Real.continuous_exp.comp_continuousOn hu).aestronglyMeasurable w605668
    have w960052 : AEMeasurable (fun y => ENNReal.ofReal (Real.sqrt (a y))) (volume.restrict Ω) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (Real.continuous_sqrt.measurable.comp_aemeasurable
        ((hFc.aestronglyMeasurable w605668).mul (w354342 _ hφ₁.neg)).aemeasurable)
    have hL2 : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ φ₀) y) Ω :=
      (w835066.fderiv_of_isOpen w976298 (m := 1) (by simp)).continuousOn_fderiv_of_isOpen w976298 le_rfl
    have hlm : AEStronglyMeasurable (fun y => w292380 φ₀ y (α' y)) (volume.restrict Ω) := by
      have w286148 := (hL2.aestronglyMeasurable w605668).prodMk hα
      have hcont : Continuous (fun p : (v506607 n →L[ℝ] v506607 n →L[ℝ] ℝ) × v506607 n =>
          (p.1 p.2 p.2 + p.1 (I • p.2) (I • p.2)) / 4) := by fun_prop
      refine (hcont.comp_aestronglyMeasurable w286148).congr (ae_of_all _ fun y => ?_)
      simp only [w292380]
    have w171211 : AEMeasurable (fun y => ENNReal.ofReal (Real.sqrt (c y))) (volume.restrict Ω) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (Real.continuous_sqrt.measurable.comp_aemeasurable
        (hlm.mul (w354342 _ hφ.continuousOn.neg)).aemeasurable)
    have hsq : ∀ x : ℝ, ENNReal.ofReal (Real.sqrt x) ^ (2 : ℝ) = ENNReal.ofReal x := by
      intro x
      rcases le_total 0 x with hx | hx
      · rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
          Real.sq_sqrt hx]
      · rw [Real.sqrt_eq_zero'.2 hx, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hx,
          ENNReal.zero_rpow_of_pos (by norm_num)]
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Ω) Real.HolderConjugate.two_two w960052 w171211
    simp only [Pi.mul_apply, hsq] at hH
    have w623877 : ‖⟪w443598, A'⟫_ℂ‖ₑ ≤ (v296260 Ω F (φ - 2 • ψ)) ^ (1 / (2 : ℝ)) *
        (∫⁻ y in Ω, ENNReal.ofReal (w292380 φ₀ y (α' y) * Real.exp (-φ y))) ^ (1 / (2 : ℝ)) := by
      rw [L2.inner_def]
      refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono_ae w167635).trans ?_)
      refine hH.trans (le_of_eq ?_)
      congr 2
      refine lintegral_congr fun y => ?_
      simp [w692773, nsmul_eq_mul]
    calc ‖⟪w443598, A'⟫_ℂ‖ₑ ^ 2 ≤ ((v296260 Ω F (φ - 2 • ψ)) ^ (1 / (2 : ℝ)) *
          (∫⁻ y in Ω, ENNReal.ofReal (w292380 φ₀ y (α' y) * Real.exp (-φ y))) ^ (1 / (2 : ℝ))) ^ 2 :=
          pow_le_pow_left' w623877 2
      _ = _ := by
          rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul]
          norm_num
  have w221876 : 0 ≤ R := setIntegral_nonneg w605668 fun y _ => by positivity
  have w471838 : ENNReal.ofReal (‖⟪w443598, A'⟫_ℂ‖ ^ 2) ≤
      ENNReal.ofReal (2 * (v296260 Ω F (φ - 2 • ψ)).toReal * R) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    refine w496678.trans ?_
    calc v296260 Ω F (φ - 2 • ψ) * ∫⁻ y in Ω, ENNReal.ofReal (w292380 φ₀ y (α' y) * Real.exp (-φ y))
        ≤ v296260 Ω F (φ - 2 • ψ) * (2 * ENNReal.ofReal R) := by
          rw [← w733085]
          gcongr
      _ = ENNReal.ofReal (2 * (v296260 Ω F (φ - 2 • ψ)).toReal * R) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_toReal hM.ne, ENNReal.ofReal_ofNat]
          ring
  rw [w115471, hA1]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 w471838

end w439130.w772194.w316222
