import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

namespace w427772

open MeasureTheory Filter Topology Set Complex
open scoped ContDiff ComplexConjugate
open w772194 (v506607 w292380 v809484 w117638 w984732 w553128)

variable {n : ℕ}

theorem v799816 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : v506607 n → F} {y : v506607 n}
    (h : ContDiffAt ℝ 2 f y) :
    (∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z) ∧ DifferentiableAt ℝ (fderiv ℝ f) y := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h.eventually (by simp)] with z hz
    exact hz.differentiableAt (by simp)
  · exact (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)

theorem w310372 {f g : v506607 n → ℝ} {y : v506607 n} (h : f =ᶠ[𝓝 y] g) (v : v506607 n) :
    w292380 f y v = w292380 g y v := by
  unfold w772194.w292380
  rw [h.fderiv.fderiv_eq]

theorem w931118 {f g : v506607 n → ℝ} {y : v506607 n} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (v : v506607 n) :
    w292380 (fun z => f z + g z) y v = w292380 f y v + w292380 g y v := by
  obtain ⟨hf1, hf2⟩ := v799816 hf
  obtain ⟨hg1, hg2⟩ := v799816 hg
  have e : fderiv ℝ (fun z => f z + g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + fderiv ℝ g z := by
    filter_upwards [hf1, hg1] with z a b
    exact (a.hasFDerivAt.add b.hasFDerivAt).fderiv
  unfold w772194.w292380
  rw [e.fderiv_eq, (show HasFDerivAt (fun z => fderiv ℝ f z + fderiv ℝ g z) _ y from
    hf2.hasFDerivAt.add hg2.hasFDerivAt).fderiv]
  simp only [add_apply]
  ring

theorem w814997 {f g : v506607 n → ℝ} {y : v506607 n} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (v : v506607 n) :
    w292380 (fun z => f z - g z) y v = w292380 f y v - w292380 g y v := by
  obtain ⟨hf1, hf2⟩ := v799816 hf
  obtain ⟨hg1, hg2⟩ := v799816 hg
  have e : fderiv ℝ (fun z => f z - g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z - fderiv ℝ g z := by
    filter_upwards [hf1, hg1] with z a b
    exact (a.hasFDerivAt.sub b.hasFDerivAt).fderiv
  unfold w772194.w292380
  rw [e.fderiv_eq, (show HasFDerivAt (fun z => fderiv ℝ f z - fderiv ℝ g z) _ y from
    hf2.hasFDerivAt.sub hg2.hasFDerivAt).fderiv]
  simp only [sub_apply]
  ring

theorem w547087 {f : v506607 n → ℝ} {y : v506607 n} (hf : ContDiffAt ℝ 2 f y) (c : ℝ)
    (v : v506607 n) : w292380 (fun z => c * f z) y v = c * w292380 f y v := by
  obtain ⟨hf1, hf2⟩ := v799816 hf
  have e : fderiv ℝ (fun z => c * f z) =ᶠ[𝓝 y] fun z => c • fderiv ℝ f z := by
    filter_upwards [hf1] with z a
    exact (a.hasFDerivAt.const_mul c).fderiv
  unfold w772194.w292380
  rw [e.fderiv_eq, (show HasFDerivAt (fun z => c • fderiv ℝ f z) _ y from
    hf2.hasFDerivAt.const_smul c).fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

theorem w754752 (c : ℝ) (y v : v506607 n) : w292380 (fun _ => c) y v = 0 := by
  unfold w772194.w292380
  simp

theorem w569492 {f g : v506607 n → ℝ} {y : v506607 n} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) (v : v506607 n) :
    w292380 (fun z => f z * g z) y v = f y * w292380 g y v + w292380 f y v * g y +
      (fderiv ℝ f y v * fderiv ℝ g y v + fderiv ℝ f y (I • v) * fderiv ℝ g y (I • v)) / 2 := by
  obtain ⟨hf1, hf2⟩ := v799816 hf
  obtain ⟨hg1, hg2⟩ := v799816 hg
  have e : fderiv ℝ (fun z => f z * g z) =ᶠ[𝓝 y]
      fun z => f z • fderiv ℝ g z + g z • fderiv ℝ f z := by
    filter_upwards [hf1, hg1] with z a b
    exact (a.hasFDerivAt.mul b.hasFDerivAt).fderiv
  have d : HasFDerivAt (fun z => f z • fderiv ℝ g z + g z • fderiv ℝ f z) _ y :=
    ((hf.differentiableAt (by simp)).hasFDerivAt.smul hg2.hasFDerivAt).add
    ((hg.differentiableAt (by simp)).hasFDerivAt.smul hf2.hasFDerivAt)
  unfold w772194.w292380
  rw [e.fderiv_eq, d.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

theorem w832099 (f : v506607 n → ℝ) (y v : v506607 n) :
    w302613 f y v = ((fderiv ℝ f y v : ℂ) - I * (fderiv ℝ f y (I • v) : ℂ)) / 2 := by
  have key : fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) := by
    by_cases h : DifferentiableAt ℝ f y
    · exact (ofRealCLM.hasFDerivAt.comp y h.hasFDerivAt).fderiv
    · have h' : ¬ DifferentiableAt ℝ (fun z => (f z : ℂ)) y := fun h' => h (by
        have := reCLM.differentiableAt.comp y h'
        convert this using 1
        funext z
        simp)
      rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt h']
      simp
  simp only [w302613, w772194.v809484, key, ContinuousLinearMap.comp_apply, ofRealCLM_apply]

theorem w523064 (f g : v506607 n → ℝ) (y v : v506607 n) :
    2 * (w302613 f y v * conj (w302613 g y v)).re =
      (fderiv ℝ f y v * fderiv ℝ g y v + fderiv ℝ f y (I • v) * fderiv ℝ g y (I • v)) / 2 := by
  rw [w832099, w832099]
  simp [Complex.mul_re, Complex.mul_im, map_ofNat]
  ring

theorem w353109 (f : v506607 n → ℝ) (y v : v506607 n) :
    |w292380 f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ ^ 2 := by
  unfold w772194.w292380
  set A := fderiv ℝ (fderiv ℝ f) y
  have hI : ‖(I • v : v506607 n)‖ = ‖v‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h1 : |A v v| ≤ ‖A‖ * ‖v‖ ^ 2 := by
    calc |A v v| = ‖A v v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖A‖ * ‖v‖ * ‖v‖ := A.le_opNorm₂ v v
      _ = _ := by ring
  have h2 : |A (I • v) (I • v)| ≤ ‖A‖ * ‖v‖ ^ 2 := by
    calc |A (I • v) (I • v)| = ‖A (I • v) (I • v)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖A‖ * ‖I • v‖ * ‖I • v‖ := A.le_opNorm₂ _ _
      _ = _ := by rw [hI]; ring
  have hp : 0 ≤ ‖A‖ * ‖v‖ ^ 2 := by positivity
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

theorem w481187 {g : v506607 n → ℂ} {y : v506607 n} (hg : DifferentiableAt ℝ (fderiv ℝ g) y)
    (u w : v506607 n) : fderiv ℝ (fun z => w117638 g z u) y w =
      (fderiv ℝ (fderiv ℝ g) y w u + I * fderiv ℝ (fderiv ℝ g) y w (I • u)) / 2 := by
  have h1 := hg.hasFDerivAt.clm_apply (hasFDerivAt_const u y)
  have h2 := hg.hasFDerivAt.clm_apply (hasFDerivAt_const (I • u) y)
  have h : HasFDerivAt (fun z => (2 : ℂ)⁻¹ * (fderiv ℝ g z u + I * fderiv ℝ g z (I • u))) _ y :=
    (h1.add (h2.const_mul I)).const_mul _
  have e : (fun z => w117638 g z u) =
      fun z => (2 : ℂ)⁻¹ * (fderiv ℝ g z u + I * fderiv ℝ g z (I • u)) := by
    funext z
    simp only [w772194.w117638]
    ring
  rw [e, h.fderiv]
  simp
  ring

theorem w355306 {g : v506607 n → ℂ} {y : v506607 n} (hg : ContDiffAt ℝ 2 g y) (u v : v506607 n) :
    w117638 (fun z => w117638 g z u) y v = w117638 (fun z => w117638 g z v) y u := by
  have hs := hg.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hd := (v799816 hg).2
  show (fderiv ℝ (fun z => w117638 g z u) y v + I * fderiv ℝ (fun z => w117638 g z u) y (I • v)) / 2 =
    (fderiv ℝ (fun z => w117638 g z v) y u + I * fderiv ℝ (fun z => w117638 g z v) y (I • u)) / 2
  rw [w481187 hd, w481187 hd, w481187 hd, w481187 hd]
  rw [hs.eq u v, hs.eq u (I • v), hs.eq (I • u) v, hs.eq (I • u) (I • v)]
  ring

theorem w892213 {f g : v506607 n → ℝ} {y : v506607 n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (v : v506607 n) :
    w302613 (fun z => f z + g z) y v = w302613 f y v + w302613 g y v := by
  rw [w832099, w832099, w832099, (show HasFDerivAt (fun z => f z + g z) _ y from
    hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  simp
  ring

theorem w810532 {f g : v506607 n → ℝ} {y : v506607 n} (h : f =ᶠ[𝓝 y] g) (v : v506607 n) :
    w302613 f y v = w302613 g y v := by
  rw [w832099, w832099, h.fderiv_eq]

theorem w551969 {τ₁ τ₂ : v506607 n → ℝ} {y : v506607 n} (h1 : ContDiffAt ℝ 2 τ₁ y)
    (h2 : ContDiffAt ℝ 2 τ₂ y) (φ : v506607 n → ℝ) (a : v506607 n) (b : ℂ) :
    w316019 (τ₁ + τ₂) φ y a b = w316019 τ₁ φ y a b + w316019 τ₂ φ y a b := by
  have hl := w931118 h1 h2 a
  have hr := w892213 (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp)) a
  simp only [w316019, Pi.add_apply]
  rw [show (τ₁ + τ₂ : v506607 n → ℝ) = fun z => τ₁ z + τ₂ z from rfl, hl, hr]
  simp only [map_add, mul_add, Complex.add_re]
  ring

theorem w403317 (φ : v506607 n → ℝ) (y a : v506607 n) (b : ℂ) : w316019 0 φ y a b = 0 := by
  have hl : w292380 (0 : v506607 n → ℝ) y a = 0 := w754752 0 y a
  simp [w316019, hl, w832099]

theorem w403759 (k : ℕ) (t : Fin k → v506607 n → ℝ) (φ : v506607 n → ℝ) (y a : v506607 n)
    (b : ℂ) (h : ∀ i, ContDiffAt ℝ 2 (t i) y) :
    w316019 (∑ i, t i) φ y a b = ∑ i, w316019 (t i) φ y a b := by
  induction k with
  | zero => simp [w403317]
  | succ k ih =>
    have hs : ContDiffAt ℝ 2 (∑ i : Fin k, t i.succ) y := by
      rw [Finset.sum_fn]
      exact ContDiffAt.sum fun i _ => h i.succ
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, w551969 (h 0) hs,
      ih (fun i => t i.succ) fun i => h i.succ]

theorem w991539 {τ τ' φ φ' : v506607 n → ℝ} {y : v506607 n} (hτ : τ =ᶠ[𝓝 y] τ')
    (hφ : φ =ᶠ[𝓝 y] φ') (a : v506607 n) (b : ℂ) : w316019 τ φ y a b = w316019 τ' φ' y a b := by
  simp only [w316019]
  rw [hτ.eq_of_nhds, hφ.eq_of_nhds, w310372 hτ, w310372 hφ, w810532 hτ]

theorem w664379 {f : v506607 n → ℂ} {z : v506607 n} (h : f =ᶠ[𝓝 z] 0) : fderiv ℝ f z = 0 := by
  rw [h.fderiv_eq]
  exact fderiv_const_apply (0 : ℂ)

theorem w040644 {F : v506607 n → ℂ} {K O : Set (v506607 n)} (hK : IsClosed K) (w458523 : K ⊆ O)
    (hF : ∀ z ∈ O, ContinuousAt F z) (h0 : ∀ z ∉ K, F z = 0) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ O
  · exact hF z hz
  · have w769612 : z ∉ K := fun h => hz (w458523 h)
    have e : (fun _ => (0 : ℂ)) =ᶠ[𝓝 z] F := by
      filter_upwards [hK.isOpen_compl.mem_nhds w769612] with w hw
      exact (h0 w hw).symm
    exact continuousAt_const.congr e

theorem w536240 {O : Set (v506607 n)} {θ : v506607 n → ℂ} (hθ : w553128 O θ) (c : ℂ) (v : v506607 n) :
    w553128 O (fun z => (fderiv ℝ θ z v + c * fderiv ℝ θ z (I • v)) / 2) := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have hD := (contDiff_infty_iff_fderiv.mp h1).2
  have hsub : Function.support (fun z => (fderiv ℝ θ z v + c * fderiv ℝ θ z (I • v)) / 2) ⊆
      Function.support (fderiv ℝ θ) := by
    intro z hz h
    rw [Function.mem_support] at hz
    apply hz
    simp [h]
  refine ⟨?_, (h2.fderiv ℝ).mono hsub, (closure_mono hsub).trans
    ((tsupport_fderiv_subset ℝ).trans h3)⟩
  exact ((hD.clm_apply contDiff_const).add
    (contDiff_const.mul (hD.clm_apply contDiff_const))).div_const 2

theorem w009287 {h : v506607 n → ℂ} (hc : ContDiff ℝ 1 h) (hs : HasCompactSupport h)
    (w : v506607 n) : Integrable (fun z => fderiv ℝ h z w) :=
  ((hc.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hs.fderiv_apply ℝ w)

theorem w039401 {h : v506607 n → ℂ} (hc : ContDiff ℝ 1 h) (hs : HasCompactSupport h)
    (w : v506607 n) : ∫ z, fderiv ℝ h z w = 0 := by
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ => (1 : ℂ)) (g := h) (v := w) (by simp) (by simpa using w009287 hc hs w)
    (by simpa using hc.continuous.integrable_of_hasCompactSupport hs)
    (fun _ _ => differentiableAt_const _) (fun x _ => hc.differentiable (by simp) x)
  simpa using this

theorem w283528 {h : v506607 n → ℂ} (hc : ContDiff ℝ 1 h) (hs : HasCompactSupport h) (c : ℂ)
    (v : v506607 n) : ∫ z, (fderiv ℝ h z v + c * fderiv ℝ h z (I • v)) / 2 = 0 := by
  rw [integral_div, integral_add (w009287 hc hs v) ((w009287 hc hs _).const_mul c),
    integral_const_mul, w039401 hc hs, w039401 hc hs]
  simp

theorem w192194 {O : Set (v506607 n)} {g θ : v506607 n → ℂ} (hO : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) (hθ : w553128 O θ) (D : (v506607 n → ℂ) → v506607 n → ℂ)
    (h0 : ∀ f z, fderiv ℝ f z = 0 → D f z = 0) (hint : ∫ z, D (fun z => g z * θ z) z = 0)
    (w728137 : ∀ z ∈ O, D (fun z => g z * θ z) z = g z * D θ z + D g z * θ z)
    (hcg : ∀ z ∈ O, ContinuousAt (D g) z) (w703197 : Continuous (D θ)) :
    ∫ y in O, g y * D θ y = -∫ y in O, D g y * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have ev : ∀ z ∉ tsupport θ, θ =ᶠ[𝓝 z] 0 := fun z hz => notMem_tsupport_iff_eventuallyEq.mp hz
  have hA : ∀ z ∉ tsupport θ, g z * D θ z = 0 := fun z hz => by
    rw [h0 θ z (w664379 (ev z hz)), mul_zero]
  have hB : ∀ z ∉ tsupport θ, D g z * θ z = 0 := fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have hP : ∀ z ∉ tsupport θ, D (fun z => g z * θ z) z = 0 := fun z hz => by
    refine h0 _ z (w664379 ?_)
    filter_upwards [ev z hz] with w hw
    simp [hw]
  have iA : Integrable (fun z => g z * D θ z) :=
    (w040644 (isClosed_tsupport θ) h3 (fun z hz =>
      (hg.continuousOn.continuousAt (hO.mem_nhds hz)).mul w703197.continuousAt) hA
      ).integrable_of_hasCompactSupport (HasCompactSupport.intro h2 hA)
  have w571457 : Integrable (fun z => D g z * θ z) :=
    (w040644 (isClosed_tsupport θ) h3 (fun z hz =>
      (hcg z hz).mul h1.continuous.continuousAt) hB
      ).integrable_of_hasCompactSupport (HasCompactSupport.intro h2 hB)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hA z (fun h => hz (h3 h))),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hB z (fun h => hz (h3 h)))]
  have sum : (∫ z, g z * D θ z) + ∫ z, D g z * θ z = 0 := by
    rw [← integral_add iA w571457, ← hint]
    congr 1
    funext z
    by_cases hz : z ∈ O
    · rw [w728137 z hz]
    · have hz' : z ∉ tsupport θ := fun h => hz (h3 h)
      rw [hA z hz', hB z hz', hP z hz', add_zero]
  exact eq_neg_of_add_eq_zero_left sum

theorem v975481 (w459039 : v825168) {O : Set (v506607 n)} {g θ : v506607 n → ℂ} (hO : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) (hθ : w553128 O θ) (v : v506607 n) :
    w553128 O (fun z => g z * θ z) ∧ w553128 O (fun z => conj (θ z)) ∧
    w553128 O (fun z => v809484 θ z v) ∧ w553128 O (fun z => w117638 θ z v) ∧
    ∫ y in O, g y * v809484 θ y v = -∫ y in O, v809484 g y v * θ y ∧
    ∫ y in O, g y * w117638 θ y v = -∫ y in O, w117638 g y v * θ y := by
  obtain ⟨h1, h2, h3⟩ := hθ
  have w121947 : ∀ f : v506607 n → ℂ, (fun z => v809484 f z v) =
      fun z => (fderiv ℝ f z v + (-I) * fderiv ℝ f z (I • v)) / 2 := fun f => by
    funext z
    simp only [w772194.v809484]
    ring
  have eB : ∀ f : v506607 n → ℂ, (fun z => w117638 f z v) =
      fun z => (fderiv ℝ f z v + I * fderiv ℝ f z (I • v)) / 2 := fun f => rfl
  have w757562 : w553128 O (fun z => v809484 θ z v) := by
    rw [w121947]
    exact w536240 ⟨h1, h2, h3⟩ (-I) v
  have w144969 : w553128 O (fun z => w117638 θ z v) := by
    rw [eB]
    exact w536240 ⟨h1, h2, h3⟩ I v
  have w801325 : w553128 O (fun z => g z * θ z) := by
    refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, h2.mul_left, tsupport_mul_subset_right.trans h3⟩
    by_cases hz : z ∈ O
    · exact (hg.contDiffAt (hO.mem_nhds hz)).mul h1.contDiffAt
    · have hz' : z ∉ tsupport θ := fun h => hz (h3 h)
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz'] with w hw
      simp [hw]
  have w225942 : w553128 O (fun z => conj (θ z)) :=
    ⟨conjCLE.contDiff.comp h1, h2.comp_left (map_zero _),
      (tsupport_comp_subset (map_zero _) θ).trans h3⟩
  have hP1 : ContDiff ℝ 1 (fun z => g z * θ z) := w801325.1.of_le (by simp)
  have dg : ∀ z ∈ O, DifferentiableAt ℝ g z := fun z hz =>
    (hg.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hz)
  have w950310 : ∀ z, DifferentiableAt ℝ θ z := fun z => h1.differentiable (by simp) z
  refine ⟨w801325, w225942, w757562, w144969, ?_, ?_⟩
  · refine w192194 hO hg ⟨h1, h2, h3⟩ (fun f z => v809484 f z v)
      (fun f z h => by simp [w772194.v809484, h]) ?_
      (fun z hz => (w459039.ring n g θ z v (dg z hz) (w950310 z)).2.2.2.2.1)
      (fun z hz => (w459039.smooth n g z v (hg.contDiffAt (hO.mem_nhds hz))).1.continuousAt)
      w757562.1.continuous
    have := w283528 hP1 w801325.2.1 (-I) v
    rw [← this, ← w121947]
  · refine w192194 hO hg ⟨h1, h2, h3⟩ (fun f z => w117638 f z v)
      (fun f z h => by simp [w772194.w117638, h]) ?_
      (fun z hz => (w459039.ring n g θ z v (dg z hz) (w950310 z)).2.2.2.2.2)
      (fun z hz => (w459039.smooth n g z v (hg.contDiffAt (hO.mem_nhds hz))).2.continuousAt)
      w144969.1.continuous
    exact w283528 hP1 w801325.2.1 I v

end w427772

theorem w427772 : w630424 := by
  intro w459039
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n f g c y v hf hg
    refine ⟨w427772.w931118 hf hg v, w427772.w814997 hf hg v,
      w427772.w547087 hf c v, w427772.w754752 c y v, ?_⟩
    rw [w427772.w569492 hf hg v, w427772.w523064]
  · intro n f g y v
    exact ⟨w427772.w353109 f y v, fun h => w427772.w310372 h v⟩
  · intro n g y u v hg
    exact w427772.w355306 hg u v
  · intro n O g θ v hO hg hθ
    exact w427772.v975481 w459039 hO hg hθ v
  · intro n k t φ y a b h
    exact w427772.w403759 k t φ y a b h
  · intro n τ τ' φ φ' y a b
    refine ⟨fun h1 h2 => w427772.w991539 h1 h2 a b, fun hy => ?_⟩
    rw [w427772.w991539 (notMem_tsupport_iff_eventuallyEq.mp hy)
      (Filter.EventuallyEq.refl _ φ) a b, w427772.w403317]

end w439130.w705092.v651840
