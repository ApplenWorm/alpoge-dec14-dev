import P.M40516

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.F.w903398

noncomputable section

open Filter Topology

theorem w829887 {α E : Type} [TopologicalSpace α] [TopologicalSpace E] {g : α → E}
    {a : α} {x : E} {Z : Set E} (hc : ContinuousAt g a) (ha : g a = x)
    (w512847 : ∀ᶠ y in 𝓝 a, g y ∈ Z) : Tendsto g (𝓝 a) (𝓝[Z] x) := by
  subst ha
  exact tendsto_nhdsWithin_iff.2 ⟨hc.tendsto, w512847⟩

theorem w886465 {N ℓ : ℕ} {S₁ S₂ S₃ : v623521 N ℓ} (h₁ : w538744 S₁ S₂) (h₂ : w538744 S₂ S₃) :
    w538744 S₁ S₃ := fun m => (h₁ m).trans (h₂ m)

theorem w281501 {N ℓ : ℕ} {T : ℕ → ℝ} {S S' : v623521 N ℓ} (h : Base T S) (hs : w538744 S' S) :
    Base T S' := by
  obtain ⟨η, hη, h⟩ := h
  exact ⟨η, hη, w758804 h hs⟩

theorem w456034 {N ℓ s : ℕ} {T : ℕ → ℝ} {S S' : v623521 N ℓ} {π : w478944 ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ} (h : w184553 T S s π A P)
    (hs : w538744 S' S) : w184553 T S' s π A P :=
  ⟨h.1, fun C => w758804 (h.2.1 C) hs, fun j =>
    ⟨(h.2.2 j).1, (h.2.2 j).2.1, (h.2.2 j).2.2.1, w758804 (h.2.2 j).2.2.2 hs⟩⟩

theorem w635270 {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T w947202 atTop) {S : v623521 N ℓ}
    (h : w524132 T S) : ∃ m, ∃ x, x ∈ S m := by
  obtain ⟨η, -, hb⟩ := h
  obtain ⟨m, hm, h1⟩ := (hb.and (hT.eventually_ge_atTop 1)).exists
  have h0 : (0 : ℝ) < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
  have hc : 0 < (S m).card := by exact_mod_cast (lt_of_lt_of_le h0 hm)
  obtain ⟨x, hx⟩ := Finset.card_pos.1 hc
  exact ⟨m, x, hx⟩

def w248185 (ℓ : ℕ) : w478944 ℓ where
  r := 0
  p := 0
  lam := fun _ => 0
  c := fun _ j => j.elim0
  κ := fun j => j.elim0
  w427085 := fun _ j => j.elim0
  w378891 := tendsto_const_nhds

theorem w690415 {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T w947202 atTop) (S : v623521 N ℓ) :
    v298554 T S 0 := by
  refine ⟨w248185 ℓ, LinearEquiv.refl ℂ _, fun j => j.elim0, Nat.zero_le _, ?_, fun j => j.elim0⟩
  intro C
  filter_upwards [hT.eventually_ge_atTop 1] with m hm x _
  have h0 : (w248185 ℓ).v885041 m x.2 = 0 := funext fun j => j.elim0
  rw [h0, norm_zero]
  exact Real.rpow_nonneg (by linarith) _

theorem w992622 {N ℓ : ℕ} (w896305 : w328232) (w550022 : w463443) (T : ℕ → ℝ) (hT : Tendsto T w947202 atTop)
    (S : v623521 N ℓ) : w670009 T S (fun _ _ => (0 : ℂ)) := by
  have h := w896305 N ℓ T hT S (fun _ => 0) _ (w550022 N ℓ T hT S).1
  simpa using h

theorem w636511 {N ℓ : ℕ} (w101332 : w366484) (w896305 : w328232) (w550022 : w463443) (T : ℕ → ℝ)
    (hT : Tendsto T w947202 atTop) (S : v623521 N ℓ) {ι : Type} (s : Finset ι)
    (g : ι → ℕ → X N ℓ → ℂ) (hg : ∀ i ∈ s, w670009 T S (g i)) :
    w670009 T S (fun m x => ∑ i ∈ s, g i m x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w992622 w896305 w550022 T hT S
  | insert b s hb ih =>
    have h1 := hg b (Finset.mem_insert_self b s)
    have h2 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have h3 := w101332 N ℓ T hT S _ _ h1 h2
    simpa [Finset.sum_insert hb] using h3

theorem w818969 {N ℓ : ℕ} (w919025 : w240865) (w550022 : w463443) (T : ℕ → ℝ)
    (hT : Tendsto T w947202 atTop) (S : v623521 N ℓ) {ι : Type} (s : Finset ι)
    (g : ι → ℕ → X N ℓ → ℂ) (hg : ∀ i ∈ s, w670009 T S (g i)) :
    w670009 T S (fun m x => ∏ i ∈ s, g i m x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (w550022 N ℓ T hT S).1
  | insert b s hb ih =>
    have h1 := hg b (Finset.mem_insert_self b s)
    have h2 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have h3 := w919025 N ℓ T hT S _ _ h1 h2
    simpa [Finset.prod_insert hb] using h3

theorem w383833 {N ℓ : ℕ} (w101332 : w366484) (w919025 : w240865) (w896305 : w328232) (w550022 : w463443) (T : ℕ → ℝ)
    (hT : Tendsto T w947202 atTop) (S : v623521 N ℓ) {n : Type} [Fintype n] [DecidableEq n]
    (w892880 : n → n → ℕ → X N ℓ → ℂ) (hM : ∀ a b, w670009 T S (w892880 a b)) :
    w670009 T S (fun m x => (Matrix.of fun a b => w892880 a b m x).det) := by
  have key : (fun m x => (Matrix.of fun a b => w892880 a b m x).det) =
      fun m x => ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm n)),
        (fun (σ : Equiv.Perm n) (m : ℕ) (x : X N ℓ) =>
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i ∈ Finset.univ, w892880 (σ i) i m x) σ m x := by
    funext m x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rfl
  rw [key]
  refine w636511 w101332 w896305 w550022 T hT S _ _ fun σ _ => ?_
  exact w896305 N ℓ T hT S (fun _ => ((Equiv.Perm.sign σ : ℤ) : ℂ)) _
    (w818969 w919025 w550022 T hT S Finset.univ (fun i => w892880 (σ i) i) fun i _ => hM _ _)

theorem w649373 {ℓ : ℕ} (κ : Fin ℓ → ℂ) (w465394 : Fin ℓ → ℂ) :
    AnalyticAt ℂ (fun E : Fin ℓ → ℂ => ∑ i, κ i * E i) w465394 := by
  have h := (∑ i, κ i • (ContinuousLinearMap.proj i : (Fin ℓ → ℂ) →L[ℂ] ℂ)).analyticAt w465394
  have e : (fun E : Fin ℓ → ℂ => ∑ i, κ i * E i) =
      ⇑(∑ i, κ i • (ContinuousLinearMap.proj i : (Fin ℓ → ℂ) →L[ℂ] ℂ)) := by
    funext E
    rw [sum_apply]
    rfl
  rw [e]
  exact h

theorem w256315 {ℓ : ℕ} (a : ℂ) (κ : Fin ℓ → ℂ) (w465394 : Fin ℓ → ℂ) :
    AnalyticAt ℂ (fun E : Fin ℓ → ℂ => a * w221971 (∑ i, κ i * E i)) w465394 := by
  have he : AnalyticAt ℂ (fun E : Fin ℓ → ℂ =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ∑ i, κ i * E i)) w465394 :=
    (analyticAt_const.mul (w649373 κ w465394)).cexp'
  exact analyticAt_const.mul he

theorem w020111 {ℓ : ℕ} (π : w478944 ℓ) (m : ℕ) (w465394 : Fin ℓ → ℂ) :
    AnalyticAt ℂ (π.v885041 m) w465394 :=
  analyticAt_pi_iff.2 fun j => w256315 (π.c m j) (fun i => ((π.κ j i : ℚ) : ℂ)) w465394

theorem w805617 {N ℓ : ℕ} (π : w478944 ℓ) (m : ℕ) (y : X N ℓ) :
    AnalyticAt ℂ (π.arg m) y := by
  have h1 : AnalyticAt ℂ (fun z : X N ℓ => π.v885041 m z.2) y :=
    (w020111 π m y.2).comp analyticAt_snd
  have h2 : AnalyticAt ℂ (fun z : X N ℓ => (π.v885041 m z.2, z.1)) y := h1.prod analyticAt_fst
  exact (analyticAt_const (v := π.lam m)).prod h2

theorem w240024 {N ℓ s : ℕ} (π : w478944 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (m : ℕ) (x : X N ℓ)
    (hP : ∀ j, AnalyticAt ℂ (P j) (π.arg m x)) : ContinuousAt (w141201 π A P m) x := by
  have w769764 : ∀ j, AnalyticAt ℂ (w390683 π P m j) x := fun j => (hP j).comp (w805617 π m x)
  have hc : ∀ j k : Fin s, ContinuousAt (fun z => fderiv ℂ (w390683 π P m j) z (w059238 A k)) x :=
    fun j k => (w769764 j).fderiv.continuousAt.clm_apply continuousAt_const
  have w557112 : Continuous (fun B : Matrix (Fin s) (Fin s) ℂ => B.det) := continuous_id.matrix_det
  have hM : ContinuousAt
      (fun z => Matrix.of fun j k : Fin s => fderiv ℂ (w390683 π P m j) z (w059238 A k)) x := by
    exact continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => hc j k
  exact w557112.continuousAt.comp hM


def w141995 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M r : ℕ}
    (L : Fin r → E →L[ℂ] ℂ) (Ψ : (Fin M → ℂ) → E) : (Fin M → ℂ) → (Fin r → ℂ) :=
  fun y => ContinuousLinearMap.pi L (Ψ y)

theorem w311771 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (w784561 : w652590) {M r : ℕ} (Z : Set E) (x : E) (Ψ : (Fin M → ℂ) → E)
    (hΨ : AnalyticAt ℂ Ψ 0) (w358223 : Ψ 0 = x) (hinj : Function.Injective (fderiv ℂ Ψ 0))
    (w512847 : ∀ᶠ y in 𝓝 0, Ψ y ∈ Z) (w121925 : E → ℂ) (w380577 : ContinuousAt w121925 x) (hJx : w121925 x ≠ 0)
    (L : Fin r → E →L[ℂ] ℂ) (D : Fin r → Fin M → E → ℂ)
    (hD : ∀ c j, ∀ᶠ y in 𝓝 0,
      L c (fderiv ℂ Ψ y (Pi.single j 1)) * w121925 (Ψ y) = D c j (Ψ y)) :
    (∃ (q : ℕ) (I : Fin q → Fin r) (J : Fin q → Fin M), q ≤ r ∧
        (Matrix.of fun a b => D (I a) (J b) x).det = 0 ∧
        ∃ᶠ z in 𝓝[Z] x, (Matrix.of fun a b => D (I a) (J b) z).det ≠ 0) ∨
    (∃ γ : ℂ → E, AnalyticAt ℂ γ 0 ∧ γ 0 = x ∧ deriv γ 0 ≠ 0 ∧
        ∀ᶠ u in 𝓝 0, γ u ∈ Z ∧ ∀ c, L c (γ u) = L c x) ∨
    (M ≤ r ∧ (r ≤ M → ∃ Θ : (Fin r → ℂ) → E, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
        ∀ᶠ w in 𝓝 0, Θ w ∈ Z ∧ ∀ c, L c (Θ w) = L c x + w c)) := by
  classical
  have w118007 : AnalyticAt ℂ (w141995 L Ψ) 0 := ((ContinuousLinearMap.pi L).analyticAt _).comp hΨ
  have w846554 : ∀ᶠ y in 𝓝 (0 : Fin M → ℂ), DifferentiableAt ℂ Ψ y :=
    hΨ.eventually_analyticAt.mono fun y hy => hy.differentiableAt
  have hentry : ∀ y, DifferentiableAt ℂ Ψ y → ∀ v c,
      fderiv ℂ (w141995 L Ψ) y v c = L c (fderiv ℂ Ψ y v) := by
    intro y hy v c
    have h1 : HasFDerivAt (w141995 L Ψ) ((ContinuousLinearMap.pi L).comp (fderiv ℂ Ψ y)) y :=
      (ContinuousLinearMap.pi L).hasFDerivAt.comp y hy.hasFDerivAt
    rw [h1.fderiv]
    rfl
  have w860779 : ∀ c, w141995 L Ψ 0 c = L c x := fun c => by rw [← w358223]; rfl
  have w841431 : ∀ (q : ℕ) (I : Fin q → Fin r) (J : Fin q → Fin M), ∀ᶠ y in 𝓝 (0 : Fin M → ℂ),
      (Matrix.of fun a b => D (I a) (J b) (Ψ y)).det =
        w121925 (Ψ y) ^ q *
          (Matrix.of fun a b => fderiv ℂ (w141995 L Ψ) y (Pi.single (J b) 1) (I a)).det := by
    intro q I J
    have h1 : ∀ᶠ y in 𝓝 (0 : Fin M → ℂ), ∀ a b,
        L (I a) (fderiv ℂ Ψ y (Pi.single (J b) 1)) * w121925 (Ψ y) = D (I a) (J b) (Ψ y) :=
      Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => hD _ _
    filter_upwards [h1, w846554] with y hy w590547
    have h2 : (Matrix.of fun a b => D (I a) (J b) (Ψ y)) =
        w121925 (Ψ y) • (Matrix.of fun a b => fderiv ℂ (w141995 L Ψ) y (Pi.single (J b) 1) (I a)) := by
      ext a b
      rw [Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, smul_eq_mul, hentry y w590547,
        ← hy a b, mul_comm]
    rw [h2, Matrix.det_smul, Fintype.card_fin]
  have hT : Tendsto Ψ (𝓝 0) (𝓝[Z] x) := w829887 hΨ.continuousAt w358223 w512847
  have w173942 : ∀ᶠ y in 𝓝 (0 : Fin M → ℂ), w121925 (Ψ y) ≠ 0 := by
    have hc : ContinuousAt (fun y => w121925 (Ψ y)) 0 :=
      ContinuousAt.comp (g := w121925) (by rw [w358223]; exact w380577) hΨ.continuousAt
    exact hc.tendsto.eventually_ne (by rw [w358223]; exact hJx)
  by_cases hrank : Module.finrank ℂ (LinearMap.range (fderiv ℂ (w141995 L Ψ) 0).toLinearMap) < M
  · by_cases w159613 : ∀ (q : ℕ) (I : Fin q → Fin r) (J : Fin q → Fin M),
        (Matrix.of fun a b => fderiv ℂ (w141995 L Ψ) 0 (Pi.single (J b) 1) (I a)).det = 0 →
        ∀ᶠ y in 𝓝 0,
          (Matrix.of fun a b => fderiv ℂ (w141995 L Ψ) y (Pi.single (J b) 1) (I a)).det = 0
    · right; left
      obtain ⟨w331914, w721897, w528902, w675145, w065593⟩ := w784561 M r (w141995 L Ψ) w118007 w159613 hrank
      have w361646 : AnalyticAt ℂ Ψ (w331914 0) := by rw [w528902]; exact hΨ
      refine ⟨fun u => Ψ (w331914 u), w361646.comp w721897, by simp only [w528902, w358223], ?_, ?_⟩
      · have hd : HasDerivAt (Ψ ∘ w331914) (fderiv ℂ Ψ (w331914 0) (deriv w331914 0)) 0 :=
          HasFDerivAt.comp_hasDerivAt (x := (0 : ℂ)) w361646.differentiableAt.hasFDerivAt
            w721897.differentiableAt.hasDerivAt
        show deriv (Ψ ∘ w331914) 0 ≠ 0
        rw [hd.deriv, w528902]
        intro h0
        exact w675145 (hinj (h0.trans (map_zero _).symm))
      · have hγt : Tendsto w331914 (𝓝 0) (𝓝 0) := by
          have := w721897.continuousAt.tendsto
          rwa [w528902] at this
        filter_upwards [hγt.eventually w512847, w065593] with u hu1 hu2
        refine ⟨hu1, fun c => ?_⟩
        have h3 := congrFun hu2 c
        rw [w860779 c] at h3
        exact h3
    · left
      push Not at w159613
      obtain ⟨q, I, J, h0, hnot⟩ := w159613
      have hq : q ≤ r := by
        by_contra hlt
        push Not at hlt
        obtain ⟨a, a', w713276, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt I (by simpa using hlt)
        refine (Filter.not_eventually.2 hnot) (Filter.Eventually.of_forall fun y => ?_)
        refine Matrix.det_zero_of_row_eq w713276 ?_
        funext b
        simp only [Matrix.of_apply, heq]
      refine ⟨q, I, J, hq, ?_, ?_⟩
      · have h1 := (w841431 q I J).self_of_nhds
        rw [w358223] at h1
        rw [h1, h0, mul_zero]
      · refine Filter.not_eventually.1 fun w000881 => (Filter.not_eventually.2 hnot) ?_
        filter_upwards [hT.eventually w000881, w841431 q I J, w173942] with y h1 h2 h3
        rw [h2] at h1
        exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ h3)
  · right; right
    push Not at hrank
    have hrn := LinearMap.finrank_range_add_finrank_ker (fderiv ℂ (w141995 L Ψ) 0).toLinearMap
    rw [Module.finrank_fin_fun] at hrn
    have w441061 : LinearMap.ker (fderiv ℂ (w141995 L Ψ) 0).toLinearMap = ⊥ :=
      Submodule.finrank_eq_zero.1 (by omega)
    have w025026 : Function.Injective (fderiv ℂ (w141995 L Ψ) 0).toLinearMap :=
      LinearMap.ker_eq_bot.1 w441061
    have hMr : M ≤ r := by
      have := LinearMap.finrank_le_finrank_of_injective w025026
      simpa using this
    refine ⟨hMr, fun hrM => ?_⟩
    have hfr : Module.finrank ℂ (Fin M → ℂ) = Module.finrank ℂ (Fin r → ℂ) := by
      simp only [Module.finrank_fin_fun]; omega
    have hsurj : Function.Surjective (fderiv ℂ (w141995 L Ψ) 0).toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 w025026
    let f' : (Fin M → ℂ) ≃L[ℂ] (Fin r → ℂ) :=
      (LinearEquiv.ofBijective (fderiv ℂ (w141995 L Ψ) 0).toLinearMap
        ⟨w025026, hsurj⟩).toContinuousLinearEquiv
    have w213258 : (f' : (Fin M → ℂ) →L[ℂ] (Fin r → ℂ)) = fderiv ℂ (w141995 L Ψ) 0 := by
      ext v : 1
      rfl
    have hGf : HasFDerivAt (w141995 L Ψ) (f' : (Fin M → ℂ) →L[ℂ] (Fin r → ℂ)) 0 := by
      rw [w213258]; exact w118007.differentiableAt.hasFDerivAt
    have hcd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) (w141995 L Ψ) 0 := w118007.contDiffAt
    have hn : (⊤ : WithTop ℕ∞) ≠ 0 := ne_of_gt (WithTop.coe_lt_top (0 : ℕ∞))
    have hstrict : HasStrictFDerivAt (w141995 L Ψ) (f' : (Fin M → ℂ) →L[ℂ] (Fin r → ℂ)) 0 :=
      hcd.hasStrictFDerivAt' hGf hn
    obtain ⟨φ, w807814, w018247, hright⟩ : ∃ φ : (Fin r → ℂ) → (Fin M → ℂ),
        AnalyticAt ℂ φ (w141995 L Ψ 0) ∧ φ (w141995 L Ψ 0) = 0 ∧
          ∀ᶠ w in 𝓝 (w141995 L Ψ 0), w141995 L Ψ (φ w) = w :=
      ⟨hcd.localInverse hGf hn, (hcd.to_localInverse hGf hn).analyticAt,
        hcd.localInverse_apply_image hGf hn, hstrict.eventually_right_inverse⟩
    refine ⟨fun w => Ψ (φ (w141995 L Ψ 0 + w)), ?_, ?_, ?_⟩
    · have h1 : AnalyticAt ℂ (fun w : Fin r → ℂ => w141995 L Ψ 0 + w) 0 :=
        analyticAt_const.add analyticAt_id
      have h2 : AnalyticAt ℂ φ (w141995 L Ψ 0 + 0) := by rw [add_zero]; exact w807814
      have h3 : AnalyticAt ℂ Ψ ((fun w => φ (w141995 L Ψ 0 + w)) 0) := by
        show AnalyticAt ℂ Ψ (φ (w141995 L Ψ 0 + 0))
        rw [add_zero, w018247]; exact hΨ
      exact AnalyticAt.comp (f := fun w => φ (w141995 L Ψ 0 + w)) h3 (h2.comp h1)
    · show Ψ (φ (w141995 L Ψ 0 + 0)) = x
      rw [add_zero, w018247, w358223]
    · have w038255 : Tendsto (fun w : Fin r → ℂ => w141995 L Ψ 0 + w) (𝓝 0) (𝓝 (w141995 L Ψ 0)) := by
        simpa using (continuous_const_add (w141995 L Ψ 0)).tendsto (0 : Fin r → ℂ)
      have w342257 : Tendsto φ (𝓝 (w141995 L Ψ 0)) (𝓝 0) := by
        have := w807814.continuousAt.tendsto
        rwa [w018247] at this
      filter_upwards [w038255.eventually hright, (w342257.comp w038255).eventually w512847] with w hw1 w503105
      refine ⟨w503105, fun c => ?_⟩
      have h4 := congrFun hw1 c
      rw [Pi.add_apply, w860779 c] at h4
      exact h4


def w960674 {N ℓ w625884 k : ℕ} (h : X N ℓ →ₗ[ℂ] (Fin w625884 → ℂ)) (J : Fin k → Fin N) :
    Fin (w625884 + k) → (X N ℓ →ₗ[ℂ] ℂ) :=
  Fin.addCases (motive := fun _ => X N ℓ →ₗ[ℂ] ℂ)
    (fun i => (LinearMap.proj i : (Fin w625884 → ℂ) →ₗ[ℂ] ℂ).comp h)
    (fun i => (LinearMap.proj (J i) : (Fin N → ℂ) →ₗ[ℂ] ℂ).comp
      (LinearMap.fst ℂ (Fin N → ℂ) (Fin ℓ → ℂ)))

theorem w592545 {N ℓ w625884 k : ℕ} (h : X N ℓ →ₗ[ℂ] (Fin w625884 → ℂ)) (J : Fin k → Fin N)
    (i : Fin w625884) (z : X N ℓ) : w960674 h J (Fin.castAdd k i) z = h z i := by
  simp [w960674]

theorem w321990 {N ℓ w625884 k : ℕ} (h : X N ℓ →ₗ[ℂ] (Fin w625884 → ℂ)) (J : Fin k → Fin N)
    (i : Fin k) (z : X N ℓ) : w960674 h J (Fin.natAdd w625884 i) z = z.1 (J i) := by
  simp [w960674]

def w783242 (N s ℓ : ℕ) : (Fin (N - s + ℓ) → ℂ) →L[ℂ] (w953077 N s ℓ → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (finSumFinEquiv i)

theorem w593458 {N s ℓ : ℕ} (y : Fin (N - s + ℓ) → ℂ) (i : w953077 N s ℓ) :
    w783242 N s ℓ y i = y (finSumFinEquiv i) := rfl

theorem w863906 {N s ℓ : ℕ} (j : Fin (N - s + ℓ)) :
    w783242 N s ℓ (Pi.single j 1) = Pi.single (finSumFinEquiv.symm j) 1 := by
  funext i
  rw [w593458]
  by_cases hij : finSumFinEquiv i = j
  · have hi : i = finSumFinEquiv.symm j := by rw [← hij]; simp
    subst hi
    simp
  · have hi : i ≠ finSumFinEquiv.symm j := fun hh => hij (by rw [hh]; simp)
    rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hi]

theorem w017643 {N s ℓ : ℕ} : Function.Injective (w783242 N s ℓ) := by
  intro y y' hy
  funext j
  have h1 := congrFun hy (finSumFinEquiv.symm j)
  simpa [w593458] using h1

def w813652 (w625884 k : ℕ) : (Fin k → ℂ) →L[ℂ] (Fin (w625884 + k) → ℂ) :=
  ContinuousLinearMap.pi fun c => Fin.addCases (motive := fun _ => (Fin k → ℂ) →L[ℂ] ℂ)
    (fun _ => 0) (fun i => ContinuousLinearMap.proj i) c

theorem w181176 {w625884 k : ℕ} (v : Fin k → ℂ) (i : Fin w625884) : w813652 w625884 k v (Fin.castAdd k i) = 0 := by
  simp [w813652]

theorem w292449 {w625884 k : ℕ} (v : Fin k → ℂ) (i : Fin k) :
    w813652 w625884 k v (Fin.natAdd w625884 i) = v i := by
  simp [w813652]

abbrev w305943 (r M : ℕ) : Type := Σ q : Fin (r + 1), (Fin q → Fin r) × (Fin q → Fin M)

def w806956 {N ℓ s w625884 k : ℕ} (π : w478944 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin w625884 → ℂ)) (J : Fin k → Fin N)
    (σ : w305943 (w625884 + k) (N - s + ℓ)) : ℕ → X N ℓ → ℂ :=
  fun m z => (Matrix.of fun a b : Fin σ.1 =>
    w979870 π A P (w960674 (h m) J (σ.2.1 a)) m (finSumFinEquiv.symm (σ.2.2 b)) z).det

theorem w047551 (w784561 : w652590) {N ℓ s a w625884 k : ℕ} (π : w478944 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin w625884 → ℂ)) (J : Fin k → Fin N)
    (hsN : s ≤ N) (hℓ₁ : w625884 ≤ ℓ) (w367486 : ¬ (1 ≤ k ∧ N - s + 1 ≤ k))
    (w770563 : ¬ (s = N ∧ k = 0 ∧ ℓ = w625884)) (m : ℕ) (x : X N ℓ) (hfx : ∀ i, f i m x = 0)
    (hPa : ∀ j, AnalyticAt ℂ (P j) (π.arg m x))
    (hG : w141201 π A P m x ≠ 0 ∧
      ∃ Ψ : (w953077 N s ℓ → ℂ) → X N ℓ, AnalyticAt ℂ Ψ 0 ∧ Ψ 0 = x ∧
        Function.Injective (fderiv ℂ Ψ 0) ∧
        (∀ᶠ y in 𝓝 0, Ψ y ∈ w381933 π P m ∧ w447645 A s (Ψ y) = w447645 A s x + y) ∧
        ∀ (g : X N ℓ →ₗ[ℂ] ℂ) (i : w953077 N s ℓ), ∀ᶠ y in 𝓝 0,
          fderiv ℂ (fun y' => g (Ψ y')) y (Pi.single i 1) * w141201 π A P m (Ψ y) =
            w979870 π A P g m i (Ψ y)) :
    (∃ i, f i m x = 0 ∧ ∃ᶠ y in 𝓝[w381933 π P m] x, f i m y ≠ 0) ∨
    (∃ σ : w305943 (w625884 + k) (N - s + ℓ), w806956 π A P h J σ m x = 0 ∧
        ∃ᶠ y in 𝓝[w381933 π P m] x, w806956 π A P h J σ m y ≠ 0) ∨
    (∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
        ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
          (fun i => (y u).1 (J i)) = fun i => x.1 (J i)) ∨
    (1 ≤ k ∧ ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
        ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
          (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i) := by
  classical
  by_cases hF : ∃ i, f i m x = 0 ∧ ∃ᶠ y in 𝓝[w381933 π P m] x, f i m y ≠ 0
  · exact Or.inl hF
  right
  have hfz : ∀ i, ∀ᶠ y in 𝓝[w381933 π P m] x, f i m y = 0 := by
    intro i
    by_contra hc
    exact hF ⟨i, hfx i, Filter.not_eventually.1 hc⟩
  obtain ⟨hJx, Ψ, w753814, w358223, w253125, w846554, w759487⟩ := hG
  have w553300 : Tendsto (w783242 N s ℓ) (𝓝 0) (𝓝 0) := by
    have h1 := (w783242 N s ℓ).continuous.tendsto 0
    rwa [map_zero] at h1
  have w142840 : AnalyticAt ℂ Ψ (w783242 N s ℓ 0) := by rw [map_zero]; exact w753814
  have w142426 : AnalyticAt ℂ (fun y => Ψ (w783242 N s ℓ y)) 0 :=
    AnalyticAt.comp (f := w783242 N s ℓ) w142840 ((w783242 N s ℓ).analyticAt 0)
  have w710348 : (fun y => Ψ (w783242 N s ℓ y)) 0 = x := by
    show Ψ (w783242 N s ℓ 0) = x
    rw [map_zero, w358223]
  have w063150 : ∀ᶠ y in 𝓝 (0 : w953077 N s ℓ → ℂ), DifferentiableAt ℂ Ψ y :=
    w753814.eventually_analyticAt.mono fun y hy => hy.differentiableAt
  have hfd : ∀ y, DifferentiableAt ℂ Ψ (w783242 N s ℓ y) →
      fderiv ℂ (fun y => Ψ (w783242 N s ℓ y)) y = (fderiv ℂ Ψ (w783242 N s ℓ y)).comp (w783242 N s ℓ) :=
    fun y hy => (hy.hasFDerivAt.comp y (w783242 N s ℓ).hasFDerivAt).fderiv
  have w913531 : Function.Injective (fderiv ℂ (fun y => Ψ (w783242 N s ℓ y)) 0) := by
    rw [hfd 0 (by rw [map_zero]; exact w753814.differentiableAt), map_zero,
      ContinuousLinearMap.coe_comp]
    exact w253125.comp w017643
  have w478091 : ∀ᶠ y in 𝓝 (0 : Fin (N - s + ℓ) → ℂ), Ψ (w783242 N s ℓ y) ∈ w381933 π P m :=
    w553300.eventually (w846554.mono fun y hy => hy.1)
  have w380577 := w240024 π A P m x hPa
  have hD : ∀ (c : Fin (w625884 + k)) (j : Fin (N - s + ℓ)),
      ∀ᶠ y in 𝓝 (0 : Fin (N - s + ℓ) → ℂ),
        (w960674 (h m) J c).toContinuousLinearMap
            (fderiv ℂ (fun y => Ψ (w783242 N s ℓ y)) y (Pi.single j 1)) *
          w141201 π A P m (Ψ (w783242 N s ℓ y)) =
        w979870 π A P (w960674 (h m) J c) m (finSumFinEquiv.symm j) (Ψ (w783242 N s ℓ y)) := by
    intro c j
    filter_upwards [w553300.eventually (w759487 (w960674 (h m) J c) (finSumFinEquiv.symm j)),
      w553300.eventually w063150] with y h1 h2
    rw [hfd y h2, ContinuousLinearMap.comp_apply, w863906, ← h1]
    congr 1
    have h3 : HasFDerivAt (fun y' => (w960674 (h m) J c) (Ψ y'))
        ((w960674 (h m) J c).toContinuousLinearMap.comp (fderiv ℂ Ψ (w783242 N s ℓ y)))
        (w783242 N s ℓ y) :=
      (w960674 (h m) J c).toContinuousLinearMap.hasFDerivAt.comp _ h2.hasFDerivAt
    rw [h3.fderiv]
    rfl
  rcases w311771 w784561 (w381933 π P m) x (fun y => Ψ (w783242 N s ℓ y)) w142426 w710348 w913531 w478091
      (w141201 π A P m) w380577 hJx (fun c => (w960674 (h m) J c).toContinuousLinearMap)
      (fun c j => w979870 π A P (w960674 (h m) J c) m (finSumFinEquiv.symm j)) hD with
    ⟨q, I, J', hq, h0, hfr⟩ | ⟨γ, w721897, w528902, w675145, w065593⟩ | ⟨hMr, hinv⟩
  · left
    exact ⟨⟨⟨q, Nat.lt_succ_of_le hq⟩, I, J'⟩, h0, hfr⟩
  · right; left
    have w441976 : Tendsto γ (𝓝 0) (𝓝[w381933 π P m] x) :=
      w829887 w721897.continuousAt w528902 (w065593.mono fun u hu => hu.1)
    refine ⟨γ, w721897, w528902, w675145, ?_⟩
    filter_upwards [w065593, Filter.eventually_all.2 fun i => w441976.eventually (hfz i)] with u hu hf
    refine ⟨hf, ?_, ?_⟩
    · funext i
      have h1 := hu.2 (Fin.castAdd k i)
      simpa [w592545] using h1
    · funext i
      have h1 := hu.2 (Fin.natAdd w625884 i)
      simpa [w321990] using h1
  · right; right
    have hk : 1 ≤ k := by
      by_contra w532320
      exact w770563 ⟨by omega, by omega, by omega⟩
    have hrM : w625884 + k ≤ N - s + ℓ := by
      by_contra hc
      exact w367486 ⟨hk, by omega⟩
    obtain ⟨Θ, w196329, w423507, w310102⟩ := hinv hrM
    refine ⟨hk, ?_⟩
    have w982066 : Tendsto (w813652 w625884 k) (𝓝 0) (𝓝 0) := by
      have h1 := (w813652 w625884 k).continuous.tendsto 0
      rwa [map_zero] at h1
    have w204462 : AnalyticAt ℂ Θ (w813652 w625884 k 0) := by rw [map_zero]; exact w196329
    have w009581 : AnalyticAt ℂ (fun v => Θ (w813652 w625884 k v)) 0 :=
      AnalyticAt.comp (f := w813652 w625884 k) w204462 ((w813652 w625884 k).analyticAt 0)
    have w684310 : Θ (w813652 w625884 k 0) = x := by rw [map_zero, w423507]
    have w000881 := w982066.eventually w310102
    have w414016 : Tendsto (fun v => Θ (w813652 w625884 k v)) (𝓝 0) (𝓝[w381933 π P m] x) :=
      w829887 w009581.continuousAt w684310 (w000881.mono fun v w573381 => w573381.1)
    refine ⟨fun v => Θ (w813652 w625884 k v), w009581, w684310, ?_⟩
    filter_upwards [w000881, Filter.eventually_all.2 fun i => w414016.eventually (hfz i)] with v w573381 hf
    refine ⟨hf, ?_, ?_⟩
    · funext i
      have h1 := w573381.2 (Fin.castAdd k i)
      simpa [w592545, w181176] using h1
    · funext i
      have h1 := w573381.2 (Fin.natAdd w625884 i)
      simpa [w321990, w292449] using h1


def v426013 {N ℓ a w625884 k : ℕ} (T : ℕ → ℝ) (f : Fin a → ℕ → X N ℓ → ℂ)
    (h : ℕ → X N ℓ →ₗ[ℂ] (Fin w625884 → ℂ)) (J : Fin k → Fin N) (S' : v623521 N ℓ) : Prop :=
  w164883 T S' ∨
  (1 ≤ k ∧ ∃ D : ℕ, ∀ᶠ m in w947202, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ D ∧
     ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (J i)) G = 0) ∨
  (0 < ℓ ∧ ℓ = w625884 ∧ ∀ C : ℝ, ∀ᶠ m in w947202, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m,
     ‖x.1 - t0‖ ≤ T m ^ (-C)) ∨
  w662836 S' (fun m x => ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
          ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
            (fun i => (y u).1 (J i)) = fun i => x.1 (J i)) ∨
  (1 ≤ k ∧ w662836 S' (fun m x => ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
     ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
       (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i))

def w563366 {N ℓ s a w625884 k : ℕ} (π : w478944 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin w625884 → ℂ))
    (J : Fin k → Fin N) : Fin a ⊕ (w305943 (w625884 + k) (N - s + ℓ) ⊕ (Unit ⊕ Unit)) → ℕ → X N ℓ → Prop
  | Sum.inl i => fun m x => f i m x = 0 ∧ ∃ᶠ y in 𝓝[w381933 π P m] x, f i m y ≠ 0
  | Sum.inr (Sum.inl σ) => fun m x => w806956 π A P h J σ m x = 0 ∧
      ∃ᶠ y in 𝓝[w381933 π P m] x, w806956 π A P h J σ m y ≠ 0
  | Sum.inr (Sum.inr (Sum.inl _)) => fun m x =>
      ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
        ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
          (fun i => (y u).1 (J i)) = fun i => x.1 (J i)
  | Sum.inr (Sum.inr (Sum.inr _)) => fun m x =>
      1 ≤ k ∧ ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
        ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
          (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i

theorem w038534 (hS : w717152) (hPf : w459733) (w756702 : w174299) (w101332 : w366484) (w919025 : w240865)
    (w896305 : w328232) (w550022 : w463443) (w281330 : w091650) (w670150 : w896922) (w292498 : w870233) (w075897 : w013628)
    (hL2 : v972529) (w469365 : w323795) (w192860 : w649542) {N ℓ a w625884 k : ℕ} (T : ℕ → ℝ)
    (hT : Tendsto T w947202 atTop) (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin w625884 → ℂ))
    (hℓ₁ : w625884 ≤ ℓ) (J : Fin k → Fin N) (w513829 : Function.Injective J) :
    ∀ (d s : ℕ) (S1 : v623521 N ℓ), N - s = d → w524132 T S1 → Base T S1 →
      (∀ i, w670009 T S1 (f i)) → (∀ i, w662836 S1 (fun m x => f i m x = 0)) → w662836 S1 (w568793 T J) →
      v298554 T S1 s → ∃ S' : v623521 N ℓ, w538744 S' S1 ∧ w524132 T S' ∧ v426013 T f h J S' := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro s S1 hd w886819 w694619 w369937 w029106 hInt w325102
  classical
  obtain ⟨π, A, P, w102971⟩ := w325102
  have hsN : s ≤ N := w102971.1
  have w838750 : ∀ w649985 : v623521 N ℓ, w538744 w649985 S1 →
      (∃ w831177 : v623521 N ℓ, w538744 w831177 w649985 ∧ w524132 T w831177 ∧ (w164883 T w831177 ∨ v298554 T w831177 (s + 1))) →
      ∃ S' : v623521 N ℓ, w538744 S' S1 ∧ w524132 T S' ∧ v426013 T f h J S' := by
    rintro w649985 h21 ⟨w831177, h32, w789047, hW | w828013⟩
    · exact ⟨w831177, w886465 h32 h21, w789047, Or.inl hW⟩
    · have hs1 : s + 1 ≤ N := by
        obtain ⟨_, _, _, ht⟩ := w828013
        exact ht.1
      have h31 := w886465 h32 h21
      obtain ⟨w005260, w954857, w503436, hO⟩ := ih (N - (s + 1)) (by omega) (s + 1) w831177 rfl w789047
        (w281501 w694619 h31) (fun i => w281330 N ℓ T S1 w831177 (f i) h31 (w369937 i))
        (fun i => w758804 (w029106 i) h31) (w758804 hInt h31) w828013
      exact ⟨w005260, w886465 w954857 h31, w503436, hO⟩
  by_cases w220074 : 1 ≤ k ∧ N - s + 1 ≤ k
  · obtain ⟨D, hD⟩ := hL2 hS N ℓ s k T hT S1 π A P w694619 w102971 w220074.1 w220074.2 J w513829 hInt
    exact ⟨S1, w192889 S1, w886819, Or.inr (Or.inl ⟨w220074.1, D, hD⟩)⟩
  by_cases w181283 : s = N ∧ k = 0 ∧ ℓ = w625884
  · obtain ⟨w551893, w532320, hℓ⟩ := w181283
    subst w551893
    by_cases w122429 : ℓ = 0
    · exact (w469365 hS _ ℓ T hT S1 π A P w122429 w886819 w694619 w102971).elim
    · obtain ⟨S', hsub, hB', w005232⟩ := w192860 hS _ ℓ T hT S1 π A P w886819 w694619 w102971
      exact ⟨S', hsub, hB', Or.inr (Or.inr (Or.inl ⟨Nat.pos_of_ne_zero w122429, hℓ, w005232⟩))⟩
  have w091380 := w292498 N ℓ s T hT S1 π A P w694619 w102971
  have hF0 := w756702 N ℓ T hT S1 π (fun w => ∀ j, AnalyticAt ℂ (P j) w) w694619 w102971.2.1
    (Filter.eventually_all.2 fun j => (w102971.2.2 j).1.eventually_analyticAt)
  have w503495 : w662836 S1 (fun m x => ∀ i, f i m x = 0) :=
    (Filter.eventually_all.2 w029106).mono fun m hm x hx i => hm i x hx
  have hcov : ∀ᶠ m in w947202, ∀ x ∈ S1 m,
      ∃ c : Fin a ⊕ (w305943 (w625884 + k) (N - s + ℓ) ⊕ (Unit ⊕ Unit)),
        x ∈ (S1 m).filter (fun x => w563366 π A P f h J c m x) := by
    filter_upwards [w091380, hF0, w503495] with m h1 h2 h3 x hx
    rcases w047551 hS.2.2.2 π A P f h J hsN hℓ₁ w220074 w181283 m x (h3 x hx)
        (h2 x hx).self_of_nhds (h1 x hx) with ⟨i, hi⟩ | ⟨σ, hσ⟩ | h4 | h5
    · exact ⟨Sum.inl i, Finset.mem_filter.2 ⟨hx, hi⟩⟩
    · exact ⟨Sum.inr (Sum.inl σ), Finset.mem_filter.2 ⟨hx, hσ⟩⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl ())), Finset.mem_filter.2 ⟨hx, h4⟩⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr ())), Finset.mem_filter.2 ⟨hx, h5⟩⟩
  obtain ⟨c, w649985, h21, w347809, w279899⟩ := w663245 hPf N ℓ T hT S1
    (Fin a ⊕ (w305943 (w625884 + k) (N - s + ℓ) ⊕ (Unit ⊕ Unit)))
    (fun c m => (S1 m).filter (fun x => w563366 π A P f h J c m x)) w886819 hcov
  have w915468 : ∀ m, ∀ x ∈ w649985 m, w563366 π A P f h J c m x :=
    fun m x hx => (Finset.mem_filter.1 (w279899 m hx)).2
  have w229121 := w281501 w694619 h21
  have w811366 := w456034 w102971 h21
  rcases c with i | σ | u | u
  · exact w838750 w649985 h21 (w670150 hS N ℓ s T hT w649985 π A P (f i) w347809 w229121 w811366
      (w281330 N ℓ T S1 w649985 (f i) h21 (w369937 i)) (Filter.Eventually.of_forall fun m x hx => w915468 m x hx))
  · have w323913 : w670009 T w649985 (w806956 π A P h J σ) :=
      w383833 w101332 w919025 w896305 w550022 T hT w649985
        (fun a b m => w979870 π A P (w960674 (h m) J (σ.2.1 a)) m (finSumFinEquiv.symm (σ.2.2 b)))
        (fun a b => w075897 N ℓ s T hT w649985 π A P w229121 w811366 (fun m => w960674 (h m) J (σ.2.1 a))
          (finSumFinEquiv.symm (σ.2.2 b)))
    exact w838750 w649985 h21 (w670150 hS N ℓ s T hT w649985 π A P (w806956 π A P h J σ) w347809 w229121 w811366 w323913
      (Filter.Eventually.of_forall fun m x hx => w915468 m x hx))
  · exact ⟨w649985, h21, w347809, Or.inr (Or.inr (Or.inr (Or.inl
      (Filter.Eventually.of_forall fun m x hx => w915468 m x hx))))⟩
  · obtain ⟨m0, x0, hx0⟩ := w635270 hT w347809
    have hk : 1 ≤ k := (w915468 m0 x0 hx0).1
    exact ⟨w649985, h21, w347809, Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hk, Filter.Eventually.of_forall fun m x hx => (w915468 m x hx).2⟩)))⟩

theorem w119037 : w817985 := by
  intro hS hPf w065425 w756702 w849775 w562449 w903367 w596448 w472340 w889093 w560103 w101332 w919025 w896305 w699200 w550022 w281330
    w670150 w292498 w075897 hL2 w469365 w192860 N ℓ a w625884 k T hT S w886819 w694619 f w369937 w029106 h hℓ₁ J w513829 hInt
  exact w038534 hS hPf w756702 w101332 w919025 w896305 w550022 w281330 w670150 w292498 w075897 hL2 w469365 w192860 T hT f h hℓ₁
    J w513829 (N - 0) 0 S rfl w886819 w694619 w369937 w029106 hInt (w690415 T hT S)

end

end w211692.F.w903398

namespace w211692.F

theorem w035878 : w817985 := w903398.w119037

end w211692.F
