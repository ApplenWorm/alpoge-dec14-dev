import Mathlib

set_option autoImplicit false

noncomputable section
namespace w810138.v818778
open Filter Topology MvPolynomial

section Analysis
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem w169586 {f : E → ℂ} (hf : Differentiable ℂ f) {a : E} (h : ∀ᶠ z in 𝓝 a, f z = 0) (z : E) :
    f z = 0 := by
  have hl : Differentiable ℂ fun s : ℂ => a + s • (z - a) := by fun_prop
  have hd : Differentiable ℂ fun s : ℂ => f (a + s • (z - a)) := hf.comp hl
  have hA : AnalyticOnNhd ℂ (fun s : ℂ => f (a + s • (z - a))) Set.univ := fun s _ => hd.analyticAt s
  have ht : Tendsto (fun s : ℂ => a + s • (z - a)) (𝓝 0) (𝓝 a) := by
    have := hl.continuous.tendsto 0
    simpa using this
  have h0 : (fun s : ℂ => f (a + s • (z - a))) =ᶠ[𝓝 0] 0 := ht.eventually h
  have := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0) h0
    (Set.mem_univ 1)
  simpa using this

theorem w491489 {ι : Type} (s : Finset ι) (f : ι → E → ℂ) (hf : ∀ i, Differentiable ℂ (f i))
    (h : ∀ i, ∃ z, f i z ≠ 0) : ∃ z, ∏ i ∈ s, f i z ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨z, hz⟩ := ih
    by_contra hc
    push Not at hc
    have hcont : Continuous fun z => ∏ j ∈ s, f j z :=
      continuous_finset_prod s fun j _ => (hf j).continuous
    have w000881 : ∀ᶠ w in 𝓝 z, ∏ j ∈ s, f j w ≠ 0 := hcont.continuousAt.eventually_ne hz
    obtain ⟨w, hw⟩ := h i
    refine hw (w169586 (hf i) (a := z) (w000881.mono fun u hu => ?_) w)
    have := hc u
    rw [Finset.prod_insert hi] at this
    exact (mul_eq_zero.1 this).resolve_right hu

theorem w677994 {ψ : E → F} {R : E →L[ℂ] F} (hd : HasFDerivAt ψ R 0) (h0 : ψ 0 = 0)
    (h : ∀ᶠ u in 𝓝 (0 : E), ψ ((2 : ℂ) • u) = (2 : ℂ) • ψ u) : ∀ᶠ u in 𝓝 (0 : E), ψ u = R u := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 h
  refine Metric.eventually_nhds_iff.2 ⟨r, hr, fun u hu => ?_⟩
  have hn : ∀ n : ℕ, ((2 : ℂ) ^ n) • ψ (((2 : ℂ) ^ n)⁻¹ • u) = ψ u := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hlt : dist (((2 : ℂ) ^ (n + 1))⁻¹ • u) 0 < r := by
        rw [dist_zero_right] at hu ⊢
        rw [norm_smul, norm_inv, norm_pow, Complex.norm_ofNat]
        have h1 : ((2 : ℝ) ^ (n + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h1) hu
      have e := hb hlt
      have e2 : (2 : ℂ) • ((2 : ℂ) ^ (n + 1))⁻¹ • u = ((2 : ℂ) ^ n)⁻¹ • u := by
        rw [smul_smul]; congr 1; field_simp; ring
      rw [e2] at e
      rw [← ih, e, smul_smul, pow_succ]
  have hc : Tendsto (fun n : ℕ => ‖(2 : ℂ) ^ n‖) atTop atTop := by
    simp only [norm_pow, Complex.norm_ofNat]
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hl := hd.lim u hc
  simp only [zero_add, h0, sub_zero, hn] at hl
  exact tendsto_nhds_unique tendsto_const_nhds hl

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

theorem w681988 {D : E →L[ℂ] F} (hD : Function.Injective D) : ∃ L : F →L[ℂ] E, ∀ v, L (D v) = v := by
  obtain ⟨L, hL⟩ := (D : E →ₗ[ℂ] F).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hD)
  exact ⟨LinearMap.toContinuousLinearMap L, fun v => LinearMap.congr_fun hL v⟩

theorem w433895 {f : E → F} {D : E →L[ℂ] F} {a : E} (hf : HasStrictFDerivAt f D a)
    (hD : Function.Injective D) : ∃ U ∈ 𝓝 a, Set.InjOn f U := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨L, hL⟩ := w681988 hD
  have h1 : HasStrictFDerivAt (fun x => L (f x)) ((ContinuousLinearEquiv.refl ℂ E : E ≃L[ℂ] E) : E →L[ℂ] E) a := by
    have := L.hasStrictFDerivAt.comp a hf
    convert this using 1
    ext v; simp [hL]
  refine ⟨_, h1.eventually_left_inverse, fun x hx y hy hxy => ?_⟩
  simp only [Set.mem_setOf_eq] at hx hy
  rw [← hx, ← hy, hxy]

theorem v403238 {f : E → F} {D : E →L[ℂ] F} {a : E} (hf : HasStrictFDerivAt f D a)
    (hD : Function.Injective D) (hdim : Module.finrank ℂ E = Module.finrank ℂ F) :
    ∃ h : F → E, (∀ᶠ y in 𝓝 (f a), f (h y) = y) ∧ h (f a) = a ∧ DifferentiableAt ℂ h (f a) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℂ E
  let e : E ≃L[ℂ] F := ((D : E →ₗ[ℂ] F).linearEquivOfInjective hD hdim).toContinuousLinearEquiv
  have h1 : HasStrictFDerivAt f (e : E →L[ℂ] F) a := by
    convert hf using 1
    ext v; rfl
  exact ⟨_, h1.eventually_right_inverse, h1.localInverse_apply_image,
    h1.to_localInverse.hasFDerivAt.differentiableAt⟩

end Analysis

section w738162
variable {σ ι : Type} [Fintype σ] [Fintype ι]

def w339150 (P : MvPolynomial σ ℂ) (y : σ → ℂ) : (σ → ℂ) →L[ℂ] ℂ :=
  ∑ o, eval y (pderiv o P) • ContinuousLinearMap.proj o

theorem w538036 (P : MvPolynomial σ ℂ) (y v : σ → ℂ) : w339150 P y v = ∑ o, eval y (pderiv o P) * v o := by
  simp [w339150]

theorem w018071 (P : MvPolynomial σ ℂ) (y : σ → ℂ) :
    HasStrictFDerivAt (fun x => eval x P) (w339150 P y) y := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    have : w339150 (C c : MvPolynomial σ ℂ) y = 0 := by ext v; simp [w339150]
    rw [this]
    simpa using hasStrictFDerivAt_const (𝕜 := ℂ) c y
  | add p q hp hq =>
    have : w339150 (p + q) y = w339150 p y + w339150 q y := by
      refine ContinuousLinearMap.ext fun v => ?_
      simp [w538036, add_mul, Finset.sum_add_distrib]
    rw [this]
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have hx : HasStrictFDerivAt (fun x : σ → ℂ => x i)
        (ContinuousLinearMap.proj i : (σ → ℂ) →L[ℂ] ℂ) y := hasStrictFDerivAt_apply i y
    have : w339150 (p * X i) y =
        eval y p • (ContinuousLinearMap.proj i : (σ → ℂ) →L[ℂ] ℂ) + y i • w339150 p y := by
      refine ContinuousLinearMap.ext fun v => ?_
      have h1 : ∀ o, eval y (pderiv o (p * X i)) * v o =
          (if o = i then eval y p * v i else 0) + y i * (eval y (pderiv o p) * v o) := by
        intro o
        rw [pderiv_mul]
        by_cases h : o = i
        · subst h; simp; ring
        · simp [h, pderiv_X_of_ne (Ne.symm h)]; ring
      rw [w538036, Finset.sum_congr rfl fun o _ => h1 o, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← w538036]
      simp
    rw [this]
    simp only [map_mul, eval_X]
    exact hp.mul hx

theorem w247572 (P : MvPolynomial σ ℂ) : Differentiable ℂ fun x : σ → ℂ => eval x P :=
  fun y => (w018071 P y).hasFDerivAt.differentiableAt

def w232148 (k : ℕ) (G : (ι → ℂ) → ℂ) : Prop :=
  ∃ P : MvPolynomial ι ℂ, P.IsHomogeneous k ∧ ∀ x, G x = eval x P

omit [Fintype ι] in
theorem w523647 {k : ℕ} {P : MvPolynomial ι ℂ} (hP : P.IsHomogeneous k) (s : ℂ) (x : ι → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i ∈ d.support, d i = k := by
    have := hP (mem_support_iff.1 hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum]
    simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

omit [Fintype ι] in
theorem w232148.w711540 {k : ℕ} {G : (ι → ℂ) → ℂ} (h : w232148 k G) (s : ℂ) (x : ι → ℂ) :
    G (s • x) = s ^ k * G x := by
  obtain ⟨P, hP, e⟩ := h
  rw [e, e, w523647 hP]

omit [Fintype ι] in
theorem w232148.mul {k l : ℕ} {G H : (ι → ℂ) → ℂ} (h : w232148 k G) (h' : w232148 l H) :
    w232148 (k + l) fun x => G x * H x := by
  obtain ⟨P, hP, e⟩ := h
  obtain ⟨Q, hQ, e'⟩ := h'
  exact ⟨P * Q, hP.mul hQ, fun x => by simp [e, e']⟩

omit [Fintype ι] in
theorem w232148.v121055 {k : ℕ} {G H : (ι → ℂ) → ℂ} (h : w232148 k G) (h' : w232148 k H) :
    w232148 k fun x => G x - H x := by
  obtain ⟨P, hP, e⟩ := h
  obtain ⟨Q, hQ, e'⟩ := h'
  exact ⟨P - Q, hP.sub hQ, fun x => by simp [e, e']⟩

omit [Fintype ι] in
theorem w232148.v227210 {κ : Type} (s : Finset κ) {k : κ → ℕ} {G : κ → (ι → ℂ) → ℂ} (h : ∀ i, w232148 (k i) (G i)) :
    w232148 (∑ i ∈ s, k i) fun x => ∏ i ∈ s, G i x := by
  choose P hP e using h
  exact ⟨∏ i ∈ s, P i, IsHomogeneous.prod s P k fun i _ => hP i, fun x => by simp [e]⟩

omit [Fintype σ] in
theorem w254252 {k : ℕ} {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous k) (W : (ι → ℂ) →ₗ[ℂ] σ → ℂ) :
    w232148 k fun x => eval (W x) P := by
  classical
  let l : σ → MvPolynomial ι ℂ := fun o => ∑ i, C (W (Pi.single i 1) o) * X i
  have hl : ∀ o, (l o).IsHomogeneous 1 := fun o =>
    IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℂ i).C_mul _
  have w573381 : ∀ x o, eval x (l o) = W x o := by
    intro x o
    have hx : x = ∑ i, x i • (Pi.single i 1 : ι → ℂ) := by
      ext j; simp [Pi.single_apply]
    conv_rhs => rw [hx]
    simp [l, map_sum, mul_comm]
  refine ⟨aeval l P, by simpa using hP.aeval l hl, fun x => ?_⟩
  have : (fun o => eval x (l o)) = W x := funext (w573381 x)
  show eval (W x) P = _
  rw [← this, aeval_eq_bind₁]
  exact (eval₂Hom_bind₁ _ _ _ _).symm

theorem w513663 {κ Z : Type} (w : Z → Option κ → ℂ)
    (hind : ∀ (k : ℕ) (P : MvPolynomial (Option κ) ℂ), P.IsHomogeneous k → pderiv none P = 0 →
      (∀ z, eval (w z) P = 0) → P = 0) :
    ∀ (k : ℕ) (P : MvPolynomial (Option κ) ℂ), P ≠ 0 → P.IsHomogeneous k → (∀ z, eval (w z) P = 0) →
      ∃ (l : ℕ) (Q : MvPolynomial (Option κ) ℂ), l ≤ k ∧ Q.IsHomogeneous l ∧ (∀ z, eval (w z) Q = 0) ∧
        ∃ z, eval (w z) (pderiv none Q) ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro P h0 hP w573381
    refine absurd (hind 0 P hP ?_ w573381) h0
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hP.totalDegree_le)]
    exact pderiv_C
  | succ k ih =>
    intro P h0 hP w573381
    by_cases h : ∃ z, eval (w z) (pderiv none P) ≠ 0
    · exact ⟨k + 1, P, le_rfl, hP, w573381, h⟩
    · push Not at h
      obtain ⟨l, Q, hl, hQ⟩ := ih (pderiv none P) (fun e => h0 (hind _ P hP e w573381))
        (by simpa using hP.pderiv (i := none)) h
      exact ⟨l, Q, hl.trans (Nat.le_succ k), hQ⟩

theorem w969277 {κ : Type} [Fintype κ] {P : MvPolynomial (Option κ) ℂ} (hP : pderiv none P = 0)
    {a : κ → ℂ} (h : ∀ᶠ u in 𝓝 a, ∃ y : Option κ → ℂ, (fun j => y (some j)) = u ∧ eval y P = 0) : P = 0 := by
  classical
  have hconst : ∀ (y : Option κ → ℂ) (s : ℂ), eval (y + s • (Pi.single none 1 : Option κ → ℂ)) P = eval y P := by
    intro y s
    have hd : ∀ s : ℂ, HasDerivAt (fun s : ℂ => eval (y + s • (Pi.single none 1 : Option κ → ℂ)) P) 0 s := by
      intro s
      have h1 : HasDerivAt (fun s : ℂ => y + s • (Pi.single none 1 : Option κ → ℂ)) (Pi.single none 1) s := by
        simpa using ((hasDerivAt_id s).smul_const (Pi.single none 1 : Option κ → ℂ)).const_add y
      have h2 := (w018071 P _).hasFDerivAt.comp_hasDerivAt s h1
      convert h2 using 1
      · rfl
      · simp [w538036, Pi.single_apply, hP]
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) s 0
    simpa using this
  have hc : Continuous fun (y : Option κ → ℂ) j => y (some j) := by fun_prop
  have ht : Tendsto (fun (y : Option κ → ℂ) j => y (some j)) (𝓝 fun o => o.elim 0 a) (𝓝 a) := hc.tendsto _
  refine MvPolynomial.funext fun x => ?_
  rw [map_zero]
  refine w169586 (w247572 P) ((ht.eventually h).mono fun y ⟨y', e, h0⟩ => ?_) x
  have : y = y' + (y none - y' none) • (Pi.single none 1 : Option κ → ℂ) := by
    ext o
    cases o with
    | none => simp
    | some j => simp [congrFun e j]
  rw [this, hconst, h0]

end w738162

end w810138.v818778
