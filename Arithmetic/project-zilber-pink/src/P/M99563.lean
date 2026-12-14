import P.M40516

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.F.w360380

noncomputable section

open Filter Topology w211692.F

section Deriv

variable {r p N : ℕ}

def w981282 (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) :
    (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ :=
  fun y => fderiv ℂ h y v

theorem w641050 {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ}
    {x : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)} (hh : AnalyticAt ℂ h x)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) : AnalyticAt ℂ (w981282 v h) x :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hh.fderiv

theorem w687738 {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ}
    {x : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)} (hh : AnalyticAt ℂ h x)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ) :
    AnalyticAt ℂ ((w981282 v)^[i] h) x := by
  induction i with
  | zero => simpa using hh
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact w641050 ih v

def w942372 (j : ℕ) : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun := w580284 j
  map_add' := by
    intro a b; funext i; simp only [w580284, Pi.add_apply]; split_ifs <;> simp
  map_smul' := by
    intro c a; funext i; simp only [w580284, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

def w048296 (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j : ℕ) :
    ((Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) →L[ℂ] ((Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :=
  (ContinuousLinearMap.fst ℂ _ _).prod
    ((ContinuousLinearMap.fst ℂ _ _ ∘L ContinuousLinearMap.snd ℂ _ _).prod
      (LinearMap.toContinuousLinearMap (A.symm.toLinearMap ∘ₗ w942372 j ∘ₗ A.toLinearMap) ∘L
        ContinuousLinearMap.snd ℂ _ _ ∘L ContinuousLinearMap.snd ℂ _ _))

theorem w471855 (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j : ℕ)
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    w048296 A j w = (w.1, w.2.1, A.symm (w580284 j (A w.2.2))) := rfl

theorem w141548 {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {j : ℕ}
    {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0) (hd : w153461 A j h)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (w573381 : w048296 A j v = v) : w153461 A j (w981282 v h) := by
  have e : h =ᶠ[𝓝 0] h ∘ w048296 A j := hd
  have e' := e.fderiv (𝕜 := ℂ)
  have hc : Tendsto (w048296 (r := r) (p := p) A j) (𝓝 0) (𝓝 0) := by
    simpa using (w048296 (r := r) (p := p) A j).continuous.tendsto 0
  have ha : ∀ᶠ y in 𝓝 0, AnalyticAt ℂ h (w048296 A j y) := hc.eventually hh.eventually_analyticAt
  unfold w153461
  filter_upwards [e', ha] with y hy hay
  simp only [w981282]
  rw [hy, fderiv_comp y hay.differentiableAt (w048296 A j).differentiableAt, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, w573381]
  rfl

theorem w291246 {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {j : ℕ}
    {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0) (hd : w153461 A j h)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (w573381 : w048296 A j v = v) (i : ℕ) :
    w153461 A j ((w981282 v)^[i] h) := by
  induction i with
  | zero => simpa using hd
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact w141548 (w687738 hh v i) ih v w573381

theorem w595442 {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    ∀ᶠ u in 𝓝 (0 : ℂ), deriv (fun u : ℂ => h (u • v)) u = w981282 v h (u • v) := by
  have hc : Tendsto (fun u : ℂ => u • v) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous fun u : ℂ => u • v := continuous_id.smul continuous_const
    have := hcont.tendsto 0
    rwa [zero_smul] at this
  filter_upwards [hc.eventually hh.eventually_analyticAt] with u hu
  have h1 : HasDerivAt (fun u : ℂ => u • v) ((1 : ℂ) • v) u := (hasDerivAt_id u).smul_const v
  have h2 := hu.differentiableAt.hasFDerivAt.comp_hasDerivAt u h1
  rw [one_smul] at h2
  exact h2.deriv

def w733344 (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) (i : ℕ) : ℂ → ℂ :=
  fun u => (w981282 v)^[i] h (u • v)

theorem w115437 {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ) :
    deriv (w733344 v h i) =ᶠ[𝓝 0] w733344 v h (i + 1) := by
  filter_upwards [w595442 (w687738 hh v i) v] with u hu
  show deriv (fun u => (w981282 v)^[i] h (u • v)) u = (w981282 v)^[i + 1] h (u • v)
  rw [hu, Function.iterate_succ_apply']

theorem w548796 {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ) :
    w733344 v h i =ᶠ[𝓝 0] iteratedDeriv i (w733344 v h 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ]
    exact (w115437 hh v i).symm.trans ih.deriv

theorem w158906 {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ)
    (h0 : w733344 v h i =ᶠ[𝓝 0] fun _ => (0 : ℂ)) (k : ℕ) :
    w733344 v h (i + k) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have := ih.deriv
    rw [deriv_const'] at this
    exact (w115437 hh v (i + k)).symm.trans this

theorem w253524 {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (w713276 : ¬ w733344 v h 0 =ᶠ[𝓝 0] fun _ => (0 : ℂ)) : ∃ d, w733344 v h d 0 ≠ 0 := by
  by_contra hcon
  simp only [not_exists, ne_eq, not_not] at hcon
  apply w713276
  have hg : AnalyticAt ℂ (w733344 v h 0) 0 := by
    have hl : AnalyticAt ℂ (fun u : ℂ => u • v) 0 := analyticAt_id.smul analyticAt_const
    exact AnalyticAt.comp_of_eq hh hl (by simp)
  obtain ⟨R, hR, w533920⟩ := hg.exists_ball_analyticOnNhd
  have hd : ∀ n, iteratedDeriv n (w733344 v h 0) 0 = 0 := fun n =>
    ((w548796 hh v n).eq_of_nhds).symm.trans (hcon n)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with z hz
  rw [← Complex.taylorSeries_eq_on_ball' hz w533920.differentiableOn]
  simp [hd]

end Deriv

section w065918

variable {N : ℕ}

theorem w194006 (j : ℕ) (i : Fin N) : w626790 N j i = if (i : ℕ) = j then 1 else 0 := rfl

theorem w381272 (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (hs : s < N) (w : Fin N → ℂ)
    (hw0 : A w ⟨s, hs⟩ ≠ 0) (hw1 : ∀ i : Fin N, (i : ℕ) < s → A w i = 0) :
    ∃ A' : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ), A'.symm (w626790 N s) = w ∧
      (∀ j : ℕ, j < s → A'.symm (w626790 N j) = A.symm (w626790 N j)) ∧
      ∀ j : ℕ, j ≤ s → ∀ t, A'.symm (w580284 j (A' t)) = A.symm (w580284 j (A t)) := by
  set c0 := A w ⟨s, hs⟩ with hc0
  set v : Fin N → ℂ := A w - w626790 N s with w573381
  have hvs : v ⟨s, hs⟩ = c0 - 1 := by simp [w573381, w194006, hc0]
  have w922674 : ∀ i : Fin N, (i : ℕ) < s → v i = 0 := by
    intro i hi
    have : (i : ℕ) ≠ s := by omega
    simp [w573381, w194006, hw1 i hi, this]
  let M : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun u => u + u ⟨s, hs⟩ • v
      map_add' := by intro a b; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := by
        intro c a; funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let Mi : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun u => u - (u ⟨s, hs⟩ / c0) • v
      map_add' := by intro a b; funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := by
        intro c a; funext i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hM : ∀ u, M u = u + u ⟨s, hs⟩ • v := fun u => rfl
  have w483325 : ∀ u, Mi u = u - (u ⟨s, hs⟩ / c0) • v := fun u => rfl
  have h1 : M.comp Mi = LinearMap.id := by
    apply LinearMap.ext; intro u; funext i
    simp only [LinearMap.comp_apply, hM, w483325, LinearMap.id_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hvs]
    field_simp
    ring
  have h2 : Mi.comp M = LinearMap.id := by
    apply LinearMap.ext; intro u; funext i
    simp only [LinearMap.comp_apply, hM, w483325, LinearMap.id_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hvs]
    field_simp
    ring
  let w706401 : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ) := LinearEquiv.ofLinearMap M Mi h1 h2
  have w262441 : ∀ u, w706401 u = u + u ⟨s, hs⟩ • v := fun u => rfl
  have hcomm : ∀ j : ℕ, j ≤ s → ∀ u, w706401 (w580284 j u) = w580284 j (w706401 u) := by
    intro j hj u; funext i
    simp only [w262441, w580284, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsj : ¬ ((⟨s, hs⟩ : Fin N) : ℕ) < j := by simp; omega
    rw [if_neg hsj]
    split_ifs with hi
    · rw [w922674 i (by omega)]; ring
    · rfl
  refine ⟨A.trans w706401.symm, ?_, ?_, ?_⟩
  · rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, w262441]
    have : w626790 N s ⟨s, hs⟩ = 1 := by simp [w194006]
    rw [this, one_smul, w573381, add_sub_cancel, LinearEquiv.symm_apply_apply]
  · intro j hj
    rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, w262441]
    have : w626790 N j ⟨s, hs⟩ = 0 := by simp [w194006]; omega
    rw [this, zero_smul, add_zero]
  · intro j hj t
    rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, LinearEquiv.trans_apply, hcomm j hj,
      LinearEquiv.apply_symm_apply]

end w065918

end

end w211692.F.w360380

namespace w211692.F.w360380

noncomputable section

open Filter Topology w211692.F

theorem finish (w756702 : w174299) (w742729 : w459733) {N ℓ s : ℕ} {T : ℕ → ℝ} (hT : Tendsto T w947202 atTop)
    {S : v623521 N ℓ} {π : w478944 ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    {Φ : π.W N → ℂ} (hB : w524132 T S) (w694619 : Base T S) (w325102 : w184553 T S s π A P)
    (hΦ : AnalyticAt ℂ Φ 0) (hD : w153461 A s Φ) (hz : w662836 S (fun m x => Φ (π.arg m x) = 0))
    (hs : s < N) (w : Fin N → ℂ) (hw0 : A w ⟨s, hs⟩ ≠ 0)
    (hw1 : ∀ i : Fin N, (i : ℕ) < s → A w i = 0)
    (w713276 : ¬ (fun u : ℂ => Φ (0, 0, u • w)) =ᶠ[𝓝 0] fun _ => (0 : ℂ)) :
    ∃ S' : v623521 N ℓ, w538744 S' S ∧ w524132 T S' ∧ v298554 T S' (s + 1) := by
  classical
  set v0 : π.W N := (0, 0, w) with w961853
  have w706694 : ∀ u : ℂ, u • v0 = ((0 : Fin π.r → ℂ), (0 : Fin π.p → ℂ), u • w) := by
    intro u; simp [w961853, Prod.smul_mk]
  have hgl : ∀ k : ℕ, w733344 v0 Φ k = fun u => (w981282 v0)^[k] Φ (0, 0, u • w) := by
    intro k; funext u; simp only [w733344, w706694]
  have hne' : ¬ w733344 v0 Φ 0 =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    rw [hgl 0]; simpa using w713276
  have w446239 : w580284 s (A w) = A w := by
    funext i; simp only [w580284]; split_ifs with h
    · exact (hw1 i h).symm
    · rfl
  have w405861 : w048296 (r := π.r) (p := π.p) A s v0 = v0 := by
    rw [w471855]; simp [w961853, w446239]
  obtain ⟨d, hd⟩ := w253524 hΦ v0 hne'
  have w579870 : (w981282 v0)^[d] Φ 0 ≠ 0 := by simpa [w733344] using hd
  have w000881 : ∀ᶠ y in 𝓝 (0 : π.W N), (w981282 v0)^[d] Φ y ≠ 0 :=
    (w687738 hΦ v0 d).continuousAt.eventually_ne w579870
  have w408410 := w756702 N ℓ T hT S π _ w694619 w325102.2.1 w000881
  let F : Fin d → v623521 N ℓ := fun i m => (S m).filter (fun x =>
    (w981282 v0)^[(i : ℕ)] Φ (π.arg m x) = 0 ∧ (w981282 v0)^[(i : ℕ) + 1] Φ (π.arg m x) ≠ 0)
  have hcov : ∀ᶠ m in w947202, ∀ x ∈ S m, ∃ i, x ∈ F i m := by
    filter_upwards [hz, w408410] with m hm1 w304552 x hx
    have h1 := hm1 x hx
    have h2 := (w304552 x hx).self_of_nhds
    have hex : ∃ k, (w981282 v0)^[k] Φ (π.arg m x) ≠ 0 := ⟨d, h2⟩
    have w532320 : Nat.find hex ≠ 0 := by
      intro h0
      have := Nat.find_spec hex
      rw [h0, Function.iterate_zero, id] at this
      exact this h1
    have w453312 : Nat.find hex ≤ d := Nat.find_min' hex h2
    refine ⟨⟨Nat.find hex - 1, by omega⟩, ?_⟩
    simp only [F, Finset.mem_filter]
    refine ⟨hx, ?_, ?_⟩
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      simpa using this
    · have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      simp only [e]; exact Nat.find_spec hex
  obtain ⟨i, S', hsub, w456627, w112639⟩ := w742729 (X N ℓ) T hT S (Fin d) F hB hcov
  obtain ⟨A', w119179, w742948, w750612⟩ := w381272 A s hs w hw0 hw1
  have w134562 : w662836 S' (fun m x => (w981282 v0)^[(i : ℕ)] Φ (π.arg m x) = 0 ∧
      (w981282 v0)^[(i : ℕ) + 1] Φ (π.arg m x) ≠ 0) :=
    Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (w112639 m hx)).2
  have w572861 : ∀ j : ℕ, j ≤ s → ∀ f : π.W N → ℂ, w153461 A' j f ↔ w153461 A j f := by
    intro j hj f; unfold w153461; simp only [w750612 j hj]
  refine ⟨S', hsub, w456627, π, A', fun j => if h : (j : ℕ) < s then P ⟨j, h⟩ else
    (w981282 v0)^[(i : ℕ)] Φ, ?_⟩
  refine ⟨by omega, fun C => w758804 (w325102.2.1 C) hsub, fun j => ?_⟩
  by_cases hj : (j : ℕ) < s
  · dsimp only
    rw [dif_pos hj]
    obtain ⟨h1, h2, h3, h4⟩ := w325102.2.2 ⟨j, hj⟩
    refine ⟨h1, (w572861 j hj.le _).2 h2, ?_, ?_⟩
    · rw [w742948 j hj]; exact h3
    · rw [w742948 j hj]; exact w758804 h4 hsub
  · have hjs : (j : ℕ) = s := by omega
    dsimp only
    rw [dif_neg hj]
    refine ⟨w687738 hΦ v0         i, ?_, ?_, ?_⟩
    · rw [hjs, w572861 s le_rfl]
      exact w291246 hΦ hD v0 w405861 i
    · rw [hjs, w119179]
      intro h0
      have w918091 : w733344 v0 Φ i =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by rw [hgl]; exact h0
      have := (w158906 hΦ v0      i w918091 (d - i)).self_of_nhds
      have w759487 : (i : ℕ) + (d - i) = d := by omega
      rw [w759487] at this
      exact hd this
    · rw [hjs, w119179]
      refine w134562.mono fun m hm x hx => ⟨(hm x hx).1, ?_⟩
      have := (hm x hx).2
      rw [Function.iterate_succ_apply'] at this
      exact this

end

end w211692.F.w360380

namespace w211692.F.w360380

noncomputable section

open Filter Topology w211692.F

theorem w232222 (a b : ℂ) : w221971 (a + b) = w221971 a * w221971 b := by
  unfold w221971; rw [← Complex.exp_add]; ring_nf

theorem w335586 (a : ℂ) : w221971 a ≠ 0 := Complex.exp_ne_zero _

theorem w425063 (a b : ℂ) : w221971 (a - b) = w221971 a / w221971 b := by
  rw [eq_div_iff (w335586 b), ← w232222, sub_add_cancel]

theorem w682405 (a : ℂ) : ‖w221971 a‖ = Real.exp (-(2 * Real.pi * a.im)) := by
  unfold w221971; rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]

theorem w056347 (n : ℕ) (a : ℂ) : w221971 ((n : ℂ) * a) = w221971 a ^ n := by
  unfold w221971; rw [← Complex.exp_nat_mul]; ring_nf

theorem w106062 {ι : Type} (s : Finset ι) (f : ι → ℂ) : w221971 (∑ i ∈ s, f i) = ∏ i ∈ s, w221971 (f i) := by
  unfold w221971; rw [Finset.mul_sum, Complex.exp_sum]

theorem w856803 {ι : Type} [Fintype ι] (v : ι → ℂ) (α : ι →₀ ℕ) : mono v α = ∏ i, v i ^ α i :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

theorem w697937 {ι : Type} (v : ι → ℂ) (a b : ι →₀ ℕ) : mono v (a + b) = mono v a * mono v b :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem w299708 {ι : Type} [Fintype ι] {v : ι → ℂ} (w573381 : ∀ i, v i ≠ 0) (α : ι →₀ ℕ) :
    mono v α ≠ 0 := by
  rw [w856803]; exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (w573381 i)

theorem w580964 {ι : Type} [Fintype ι] (v : ι → ℂ) (α : ι →₀ ℕ) :
    ‖mono v α‖ = ∏ i, ‖v i‖ ^ α i := by
  rw [w856803, norm_prod]; simp [norm_pow]

theorem w168715 {ι : Type} [Fintype ι] (v w : ι → ℂ) (α : ι →₀ ℕ) :
    mono (fun i => v i * w i) α = mono v α * mono w α := by
  rw [w856803, w856803, w856803, ← Finset.prod_mul_distrib]; simp [mul_pow]

def v957260 {ι : Type} (α : ι →₀ ℕ) : ℕ := α.sum fun _ n => n

theorem w445574 {ι : Type} [Fintype ι] (α : ι →₀ ℕ) : v957260 α = ∑ i, α i :=
  Finsupp.sum_fintype _ _ (fun _ => rfl)

theorem w369510 {ι : Type} [Fintype ι] (u : ℂ) (v : ι → ℂ) (α : ι →₀ ℕ) :
    mono (u • v) α = u ^ v957260 α * mono v α := by
  rw [w856803, w856803, w445574, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  simp [mul_pow]

theorem w708927 {ℓ : ℕ} (π : w478944 ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (β : Fin π.p →₀ ℕ) :
    mono (π.v885041 m E) β = mono (π.c m) β * w221971 (∑ i, ((w927159 π.κ β i : ℚ) : ℂ) * E i) := by
  have h1 : π.v885041 m E = fun j => π.c m j * w221971 (∑ i, ((π.κ j i : ℚ) : ℂ) * E i) := rfl
  rw [h1, w168715]
  congr 1
  rw [w856803]
  simp only [← w056347, ← w106062]
  congr 1
  unfold w927159
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
    Rat.cast_natCast, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem w176917 {f : ℕ → ℝ} (h : Tendsto (fun m => |f m|) w947202 atTop) :
    Tendsto f w947202 atTop ∨ Tendsto (fun m => -f m) w947202 atTop := by
  have h0 : ∀ᶠ m in (Filter.hyperfilter ℕ : Ultrafilter ℕ), 0 ≤ f m ∨ f m < 0 :=
    Filter.Eventually.of_forall fun m => le_or_gt 0 (f m)
  rcases (Ultrafilter.eventually_or).mp h0 with h1 | h1
  · left
    exact h.congr' (h1.mono fun m hm => abs_of_nonneg hm)
  · right
    exact h.congr' (h1.mono fun m hm => abs_of_neg hm)

theorem w218367 {α : Type} {T : ℕ → ℝ} (hT : Tendsto T w947202 atTop) {S : w211555 α}
    (hB : w524132 T S) : ∀ᶠ m in w947202, (S m).Nonempty := by
  obtain ⟨η, -, h⟩ := hB
  filter_upwards [h, hT.eventually_ge_atTop 1] with m hm h1
  have : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
  have : 0 < (S m).card := by exact_mod_cast this.trans_le hm
  exact Finset.card_pos.mp this

theorem w615784 (w756702 : w174299) {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T w947202 atTop) {S : v623521 N ℓ}
    {π : w478944 ℓ} (hB : w524132 T S) (w694619 : Base T S) (hA : w668408 T π S) {Φ : π.W N → ℂ}
    (hΦ : ContinuousAt Φ 0) (h0 : Φ 0 ≠ 0) (hz : w662836 S (fun m x => Φ (π.arg m x) = 0)) : False := by
  have w000881 : ∀ᶠ y in 𝓝 (0 : π.W N), Φ y ≠ 0 := hΦ.eventually_ne h0
  have w408410 := w756702 N ℓ T hT S π _ w694619 hA w000881
  obtain ⟨m, ⟨h1, h2⟩, h3⟩ := ((w408410.and hz).and (w218367 hT hB)).exists
  obtain ⟨x, hx⟩ := h3
  exact (h1 x hx).self_of_nhds (h2 x hx)

theorem w025555 {a b : ℕ} (f : ℕ → Fin a → ℂ) (g : ℕ → Fin b → ℂ)
    (hf : Tendsto f w947202 (𝓝 0)) (hg : Tendsto g w947202 (𝓝 0)) :
    Tendsto (fun m => Fin.append (f m) (g m)) w947202 (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left, Pi.zero_apply]; exact tendsto_pi_nhds.mp hf i
  · simp only [Fin.append_right, Pi.zero_apply]; exact tendsto_pi_nhds.mp hg i

def w248225 {ℓ : ℕ} (π : w478944 ℓ) (k : ℕ) (μ : ℕ → Fin k → ℂ) (hμ : Tendsto μ w947202 (𝓝 0)) : w478944 ℓ where
  r := π.r + k
  p := π.p
  lam := fun m => Fin.append (π.lam m) (μ m)
  c := π.c
  κ := π.κ
  w427085 := π.w427085
  w378891 := w025555 _ _ π.w378891 hμ

theorem w615394 {ℓ : ℕ} (π : w478944 ℓ) (k : ℕ) (μ : ℕ → Fin k → ℂ) (hμ : Tendsto μ w947202 (𝓝 0)) :
    (w248225 π k μ hμ).v885041 = π.v885041 := rfl

theorem w565781 {N ℓ : ℕ} {T : ℕ → ℝ} {S : v623521 N ℓ} {π : w478944 ℓ} (k : ℕ) (μ : ℕ → Fin k → ℂ)
    (hμ : Tendsto μ w947202 (𝓝 0)) (h : w668408 T π S) : w668408 T (w248225 π k μ hμ) S := h

def w763469 {ℓ : ℕ} (π : w478944 ℓ) (k : ℕ) (c' : ℕ → Fin k → ℂ) (κ' : Fin k → Fin ℓ → ℚ)
    (hc : ∀ m i, c' m i ≠ 0) : w478944 ℓ where
  r := π.r
  p := π.p + k
  lam := π.lam
  c := fun m => Fin.append (π.c m) (c' m)
  κ := Fin.append π.κ κ'
  w427085 := by
    intro m j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]; exact π.w427085 m i
    · simp only [Fin.append_right]; exact hc m i
  w378891 := π.w378891

theorem w641556 {ℓ : ℕ} (π : w478944 ℓ) (k : ℕ) (c' : ℕ → Fin k → ℂ) (κ' : Fin k → Fin ℓ → ℚ)
    (hc : ∀ m i, c' m i ≠ 0) (m : ℕ) (E : Fin ℓ → ℂ) :
    (w763469 π k c' κ' hc).v885041 m E =
      Fin.append (π.v885041 m E) (fun i => c' m i * w221971 (∑ l, ((κ' i l : ℚ) : ℂ) * E l)) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [w478944.v885041, w763469, Fin.append_left]
  · simp [w478944.v885041, w763469, Fin.append_right]

theorem w674608 {N ℓ : ℕ} {T : ℕ → ℝ} {S : v623521 N ℓ} {π : w478944 ℓ} (k : ℕ) (c' : ℕ → Fin k → ℂ)
    (κ' : Fin k → Fin ℓ → ℚ) (hc : ∀ m i, c' m i ≠ 0) (h : w668408 T π S)
    (hn : ∀ C : ℝ, w662836 S (fun m x => ∀ i,
      ‖c' m i * w221971 (∑ l, ((κ' i l : ℚ) : ℂ) * x.2 l)‖ ≤ T m ^ (-C))) :
    w668408 T (w763469 π k c' κ' hc) S := by
  intro C
  filter_upwards [h C, hn C] with m h1 h2 x hx
  rw [w641556]
  have h0 : 0 ≤ T m ^ (-C) := (norm_nonneg _).trans (h1 x hx)
  refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]; exact (norm_le_pi_norm _ i).trans (h1 x hx)
  · rw [Fin.append_right]; exact h2 x hx i

def w344057 (s : ℕ) {N : ℕ} (u : Fin N → ℂ) : Fin (N - s) → ℂ := fun k => u ⟨s + k, by omega⟩

def v758983 (s : ℕ) {N : ℕ} (c : Fin (N - s) → ℂ) : Fin N → ℂ :=
  fun i => if h : s ≤ (i : ℕ) then c ⟨i - s, by omega⟩ else 0

theorem w977319 (s : ℕ) {N : ℕ} (c : Fin (N - s) → ℂ) : w344057 s (v758983 s c) = c := by
  funext k; simp [w344057, v758983]

theorem w085050 (s : ℕ) {N : ℕ} (u : Fin N → ℂ) : v758983 s (w344057 s u) = w580284 s u := by
  funext i; simp only [v758983, w344057, w580284]
  by_cases h : s ≤ (i : ℕ)
  · rw [dif_pos h, if_neg (by omega)]; congr 1; ext; simp; omega
  · rw [dif_neg h, if_pos (by omega)]

theorem w505042 (s : ℕ) {N : ℕ} (u : Fin N → ℂ) : w344057 s (w580284 s u) = w344057 s u := by
  funext k; simp [w344057, w580284]

theorem w523088 (s : ℕ) {N : ℕ} (a : ℂ) (u : Fin N → ℂ) : w344057 s (a • u) = a • w344057 s u := rfl

theorem w453926 (s : ℕ) {N : ℕ} : w344057 s (0 : Fin N → ℂ) = 0 := rfl

def w374171 (s : ℕ) {N : ℕ} : (Fin N → ℂ) →ₗ[ℂ] (Fin (N - s) → ℂ) where
  toFun := w344057 s
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def w903322 (s : ℕ) {N : ℕ} : (Fin (N - s) → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun := v758983 s
  map_add' := by intro a b; funext i; simp only [v758983, Pi.add_apply]; split_ifs <;> simp
  map_smul' := by
    intro a b; funext i; simp only [v758983, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem w618743 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →ₗ[ℂ] F) (x : E) : AnalyticAt ℂ L x := by
  have := (LinearMap.toContinuousLinearMap L).analyticAt x
  rwa [LinearMap.coe_toContinuousLinearMap'] at this

theorem w563747 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} [Fintype ι]
    {f : E → ι → ℂ} {x : E} (hf : ∀ i, AnalyticAt ℂ (fun y => f y i) x) (α : ι →₀ ℕ) :
    AnalyticAt ℂ (fun y => mono (f y) α) x := by
  simp only [w856803]
  exact Finset.analyticAt_fun_prod _ fun i _ => (hf i).pow _

end

end w211692.F.w360380

namespace w211692.F.w360380

noncomputable section

open Filter Topology w211692.F

theorem w823431 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} [Fintype ι]
    {f : E → ι → ℂ} {x : E} (h : ∀ i, AnalyticAt ℂ (fun y => f y i) x) : AnalyticAt ℂ f x :=
  analyticAt_pi_iff.mpr h

def w249102 {p : ℕ} (u : ℕ → Fin p → ℝ) (m : ℕ) (β : Fin p →₀ ℕ) : ℝ := ∑ j, (β j : ℝ) * u m j

def w706292 {p : ℕ} (u : ℕ → Fin p → ℝ) (β β' : Fin p →₀ ℕ) : Prop :=
  Tendsto (fun m => w249102 u m β' - w249102 u m β) w947202 atTop

theorem w334467 {p : ℕ} (u : ℕ → Fin p → ℝ) (m : ℕ) (a b : Fin p →₀ ℕ) :
    w249102 u m (a + b) = w249102 u m a + w249102 u m b := by
  simp [w249102, add_mul, Finset.sum_add_distrib]

theorem w496293 {p : ℕ} (u : ℕ → Fin p → ℝ) (m : ℕ) : w249102 u m 0 = 0 := by simp [w249102]

theorem w475574 {p : ℕ} {u : ℕ → Fin p → ℝ}
    (hu : ∀ γ : Fin p → ℤ, γ ≠ 0 → Tendsto (fun m => |∑ j, (γ j : ℝ) * u m j|) w947202 atTop) :
    IsStrictTotalOrder (Fin p →₀ ℕ) (w706292 u) where
  trichotomous a b hab hba := by
    by_contra w713276
    let γ : Fin p → ℤ := fun j => (b j : ℤ) - a j
    have hγ : γ ≠ 0 := by
      intro h; apply w713276; ext j
      have := congrFun h j
      simp only [γ, Pi.zero_apply, sub_eq_zero] at this
      exact_mod_cast this.symm
    have key : (fun m => ∑ j, (γ j : ℝ) * u m j) = fun m => w249102 u m b - w249102 u m a := by
      funext m; simp [γ, w249102, sub_mul, Finset.sum_sub_distrib]
    rcases w176917 (hu γ hγ) with h | h
    · rw [key] at h; exact hab h
    · apply hba
      unfold w706292
      refine h.congr fun m => ?_
      have := congrFun key m
      rw [this]; ring
  irrefl a h := by
    unfold w706292 at h
    simp only [sub_self] at h
    exact not_tendsto_const_atTop (0 : ℝ) w947202 h
  trans a b c h1 h2 := by
    unfold w706292 at *
    rw [tendsto_atTop] at *
    intro x
    filter_upwards [h1 (x / 2), h2 (x / 2)] with m hm1 w304552
    linarith

theorem w066049 {p : ℕ} {u : ℕ → Fin p → ℝ} {a b : Fin p →₀ ℕ} (c : Fin p →₀ ℕ)
    (h : w706292 u a b) : w706292 u (a + c) (b + c) := by
  unfold w706292 at *
  refine h.congr fun m => ?_
  rw [w334467, w334467]; ring

theorem w864604 {p : ℕ} {u : ℕ → Fin p → ℝ} {T : ℕ → ℝ} (hT : Tendsto T w947202 atTop)
    (w463900 : ∀ᶠ m in w947202, ∀ j, Real.log (T m) ≤ u m j) {b : Fin p →₀ ℕ} (hb : b ≠ 0) :
    w706292 u 0 b := by
  unfold w706292
  obtain ⟨w271445, hj0⟩ : ∃ j, b j ≠ 0 := by
    by_contra h; push Not at h; exact hb (Finsupp.ext h)
  refine tendsto_atTop_mono' w947202 ?_ (Real.tendsto_log_atTop.comp hT)
  filter_upwards [w463900, hT.eventually_ge_atTop 1] with m hm w857782
  have w308160 : 0 ≤ Real.log (T m) := Real.log_nonneg w857782
  rw [w496293, sub_zero, Function.comp_apply]
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ (b j : ℝ) * u m j := fun j _ =>
    mul_nonneg (Nat.cast_nonneg _) (w308160.trans (hm j))
  have h1 : (b w271445 : ℝ) * u m w271445 ≤ w249102 u m b :=
    Finset.single_le_sum hnn (Finset.mem_univ w271445)
  have h2 : (1 : ℝ) ≤ b w271445 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
  have h3 : u m w271445 ≤ (b w271445 : ℝ) * u m w271445 := by nlinarith [hm w271445]
  linarith [hm w271445]

theorem w624249 {ℓ : ℕ} (ρ : w478944 ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin ρ.p) : ρ.v885041 m E j ≠ 0 :=
  mul_ne_zero (ρ.w427085 m j) (w335586 _)

end

end w211692.F.w360380

namespace w211692.F.w360380

noncomputable section

open Filter Topology w211692.F

theorem w671584 {ℓ : ℕ} (π : w478944 ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (w605702 : Tendsto (fun m => Fin.append (π.lam m) (b m)) w947202 (𝓝 0)) (m : ℕ) (E : Fin ℓ → ℂ)
    (j : Fin π.p) : ‖(π.w453730 b hb w605702).v885041 m E j‖ = ‖π.v885041 m E j‖ / ‖b m j‖ := by
  simp only [w478944.v885041, w478944.w453730, norm_mul, norm_div]; ring

theorem w424281 {ℓ : ℕ} (π : w478944 ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (w605702 : Tendsto (fun m => Fin.append (π.lam m) (b m)) w947202 (𝓝 0)) (m : ℕ) (E : Fin ℓ → ℂ)
    (j : Fin π.p) :
    (π.w453730 b hb w605702).lam m (Fin.natAdd π.r j) * (π.w453730 b hb w605702).v885041 m E j = π.v885041 m E j := by
  simp only [w478944.v885041, w478944.w453730, Fin.append_right]
  field_simp [hb m j]

theorem w600378 {ℓ : ℕ} (π : w478944 ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (w605702 : Tendsto (fun m => Fin.append (π.lam m) (b m)) w947202 (𝓝 0)) (m : ℕ) (i : Fin π.r) :
    (π.w453730 b hb w605702).lam m (Fin.castAdd π.p i) = π.lam m i := by
  simp only [w478944.w453730, Fin.append_left]

theorem v746314 (w392273 : w367924) (w396003 : w647100) {N ℓ s : ℕ} {T : ℕ → ℝ}
    (hT : Tendsto T w947202 atTop) {S : v623521 N ℓ} {π : w478944 ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)}
    {Φ : π.W N → ℂ} (hB : w524132 T S) (hA : w668408 T π S) (hΦ : AnalyticAt ℂ Φ 0) (hD : w153461 A s Φ) :
    ∃ (ρ : w478944 ℓ) (w233421 : ρ.W N → ℂ) (x0 : ℕ → X N ℓ), v162585 ρ π ∧ w668408 T ρ S ∧
      AnalyticAt ℂ w233421 0 ∧ w153461 A s w233421 ∧ (∀ m y, w233421 (ρ.arg m y) = Φ (π.arg m y)) ∧
      (∀ᶠ m in w947202, x0 m ∈ S m) ∧
      ∀ γ : Fin ρ.p → ℤ, γ ≠ 0 →
        Tendsto (fun m => |∑ j, (γ j : ℝ) * -Real.log ‖ρ.v885041 m (x0 m).2 j‖|) w947202 atTop := by
  classical
  have w713276 := w218367 hT hB
  let x0 : ℕ → X N ℓ := fun m => if h : (S m).Nonempty then h.choose else 0
  have hx0 : ∀ᶠ m in w947202, x0 m ∈ S m := w713276.mono fun m hm => by
    simp only [x0, dif_pos hm]; exact hm.choose_spec
  let v : ℕ → Fin π.p → ℝ := fun m j => -Real.log ‖π.v885041 m (x0 m).2 j‖
  obtain ⟨sh, w430599, w395875, w384267⟩ := w392273 T hT π.p v
  let b : ℕ → Fin π.p → ℂ := fun m j => ((Real.exp (-sh m j) : ℝ) : ℂ)
  have hb : ∀ m j, b m j ≠ 0 := fun m j => by
    simp only [b, ne_eq, Complex.ofReal_eq_zero]; exact Real.exp_ne_zero _
  have hnb : ∀ m j, ‖b m j‖ = Real.exp (-sh m j) := fun m j => by
    simp only [b, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hbt : Tendsto b w947202 (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro j
    have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (w430599 j)
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
    simpa [b, Function.comp_def] using h2
  have w804725 : ∀ᶠ m in w947202, ∀ j, ‖(b m j)⁻¹‖ ≤ T m := by
    filter_upwards [w395875, hT.eventually_gt_atTop 0] with m hm hTm j
    rw [norm_inv, hnb, ← Real.exp_neg, neg_neg]
    calc Real.exp (sh m j) ≤ Real.exp (Real.log (T m)) := Real.exp_le_exp.mpr (hm j)
      _ = T m := Real.exp_log hTm
  obtain ⟨w605702, w148116, w826301⟩ := w396003 N ℓ T hT S π b hb hbt w804725
  have hu : ∀ m (j : Fin π.p),
      -Real.log ‖(π.w453730 b hb w605702).v885041 m (x0 m).2 j‖ = v m j - sh m j := by
    intro m j
    rw [w671584, hnb, Real.log_div (norm_ne_zero_iff.mpr (w624249 π m _ j))
      (Real.exp_pos _).ne', Real.log_exp]
    simp only [v]; ring
  have w783849 : ((fun i => (0 : (π.w453730 b hb w605702).W N).1 (Fin.castAdd π.p i),
      fun j => (0 : (π.w453730 b hb w605702).W N).1 (Fin.natAdd π.r j) *
        (0 : (π.w453730 b hb w605702).W N).2.1 j, (0 : (π.w453730 b hb w605702).W N).2.2) : π.W N) = 0 := by
    refine Prod.ext (funext fun i => rfl) (Prod.ext (funext fun j => ?_) rfl)
    show (0 : ℂ) * 0 = 0
    exact mul_zero 0
  refine ⟨π.w453730 b hb w605702, fun w => Φ (fun i => w.1 (Fin.castAdd π.p i),
    fun j => w.1 (Fin.natAdd π.r j) * w.2.1 j, w.2.2), x0, w148116, w826301 hA, ?_, ?_, ?_, hx0, ?_⟩
  · let Z := (π.w453730 b hb w605702).W N
    refine AnalyticAt.comp_of_eq hΦ ?_ ?_
    · refine AnalyticAt.prod (w823431 fun i => ?_) (AnalyticAt.prod (w823431 fun j => ?_) ?_)
      · exact w618743 (E := Z) (LinearMap.proj (Fin.castAdd π.p i) ∘ₗ LinearMap.fst ℂ _ _) 0
      · exact (w618743 (E := Z) (LinearMap.proj (Fin.natAdd π.r j) ∘ₗ LinearMap.fst ℂ _ _) 0).mul
          (w618743 (E := Z) (LinearMap.proj j ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0)
      · exact w618743 (E := Z) (LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
    · exact w783849
  ·
    have hc : Tendsto (fun w : (π.w453730 b hb w605702).W N => ((fun i => w.1 (Fin.castAdd π.p i),
        fun j => w.1 (Fin.natAdd π.r j) * w.2.1 j, w.2.2) : π.W N)) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun w : (π.w453730 b hb w605702).W N => ((fun i => w.1 (Fin.castAdd π.p i),
          fun j => w.1 (Fin.natAdd π.r j) * w.2.1 j, w.2.2) : π.W N)) := by
        refine Continuous.prodMk (continuous_pi fun i => ?_) (Continuous.prodMk
          (continuous_pi fun j => ?_) ?_)
        · exact (continuous_apply _).comp continuous_fst
        · exact ((continuous_apply _).comp continuous_fst).mul
            ((continuous_apply _).comp (continuous_fst.comp continuous_snd))
        · exact continuous_snd.comp continuous_snd
      have := hcont.tendsto 0
      rwa [w783849] at this
    have := hc.eventually hD
    unfold w153461
    filter_upwards [this] with w hw
    exact hw
  · intro m y
    simp only [w478944.arg]
    congr 1
    refine Prod.ext (funext fun i => w600378 π b hb w605702 m i) (Prod.ext (funext fun j => ?_) rfl)
    exact w424281 π b hb w605702 m y.2 j
  · intro γ hγ
    show Tendsto (fun m => |∑ j : Fin π.p, (γ j : ℝ) *
      -Real.log ‖(π.w453730 b hb w605702).v885041 m (x0 m).2 j‖|) w947202 atTop
    simp only [hu]
    exact w384267 γ hγ

end

end w211692.F.w360380

namespace w211692.F.w360380

noncomputable section

open Filter Topology w211692.F

theorem v537254 (w756702 : w174299) (w732960 : w104877) {N ℓ s : ℕ} {T : ℕ → ℝ} (hT : Tendsto T w947202 atTop)
    {S : v623521 N ℓ} {ρ : w478944 ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {w233421 : ρ.W N → ℂ}
    (w694619 : Base T S) (hA : w668408 T ρ S) (hΦ : AnalyticAt ℂ w233421 0) (hD : w153461 A s w233421)
    (x0 : ℕ → X N ℓ) (hx0 : ∀ᶠ m in w947202, x0 m ∈ S m)
    (hγ : ∀ γ : Fin ρ.p → ℤ, γ ≠ 0 →
      Tendsto (fun m => |∑ j, (γ j : ℝ) * -Real.log ‖ρ.v885041 m (x0 m).2 j‖|) w947202 atTop) :
    ∃ (r' : ℕ) (lp : ℕ → Fin r' → ℂ), Tendsto lp w947202 (𝓝 0) ∧
      ∃ (Af : Finset ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ)))
        (a : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → (Fin ρ.r → ℂ) × (Fin r' → ℂ) → ℂ)
        (U : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) →
          (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) → ℂ),
        Set.InjOn (w927159 ρ.κ) (Prod.snd '' (Af : Set ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ)))) ∧
        (∀ q ∈ Af, AnalyticAt ℂ (U q) 0 ∧ U q 0 = 1) ∧
        w662836 S (fun m x => ∀ᶠ y in 𝓝 x, w233421 (ρ.arg m y) =
          ∑ q ∈ Af, a q (ρ.lam m, lp m) * mono (w344057 s (A y.1)) q.1 * mono (ρ.v885041 m y.2) q.2 *
            U q (ρ.lam m, lp m, w344057 s (A y.1), ρ.v885041 m y.2)) := by
  classical
  let u : ℕ → Fin ρ.p → ℝ := fun m j => -Real.log ‖ρ.v885041 m (x0 m).2 j‖
  have hlt : IsStrictTotalOrder (Fin ρ.p →₀ ℕ) (w706292 u) := w475574 (u := u) hγ
  have w225177 : ∀ᶠ m in w947202, ∀ j, Real.log (T m) ≤ u m j := by
    filter_upwards [hA 1, hx0, hT.eventually_gt_atTop 0] with m h1 h2 hTm j
    have h3 : ‖ρ.v885041 m (x0 m).2 j‖ ≤ (T m)⁻¹ := by
      have := (norm_le_pi_norm _ j).trans (h1 _ h2); rwa [Real.rpow_neg_one] at this
    have h4 : 0 < ‖ρ.v885041 m (x0 m).2 j‖ := norm_pos_iff.mpr (w624249 ρ m _ j)
    have := Real.log_le_log h4 h3
    rw [Real.log_inv] at this
    simp only [u]; linarith
  have w579418 : ∀ β : Fin ρ.p →₀ ℕ, β ≠ 0 → w706292 u 0 β := fun β hβ => w864604 hT w225177 hβ
  have w081924 : ∀ a b c : Fin ρ.p →₀ ℕ, w706292 u a b → w706292 u (a + c) (b + c) :=
    fun a b c h => w066049 c h
  obtain ⟨r', β, β', w794384, hrep⟩ :=
    w732960 (Fin ρ.r) (Fin (N - s)) (Fin ρ.p) ℓ (w706292 u) hlt w081924 w579418 ρ.κ
  let lp : ℕ → Fin r' → ℂ := fun m i =>
    mono (ρ.v885041 m (x0 m).2) (β i) / mono (ρ.v885041 m (x0 m).2) (β' i)
  have hnorm : ∀ m (γ : Fin ρ.p →₀ ℕ), ‖mono (ρ.v885041 m (x0 m).2) γ‖ = Real.exp (-w249102 u m γ) := by
    intro m γ
    rw [w580964, w249102, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h4 : 0 < ‖ρ.v885041 m (x0 m).2 j‖ := norm_pos_iff.mpr (w624249 ρ m _ j)
    rw [show -((γ j : ℝ) * u m j) = ((γ j : ℕ) : ℝ) * Real.log ‖ρ.v885041 m (x0 m).2 j‖ by
      simp only [u]; ring]
    rw [← Real.log_pow, Real.exp_log (pow_pos h4 _)]
  have w159769 : Tendsto lp w947202 (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i
    rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
    have : (fun m => ‖lp m i‖) = fun m => Real.exp (-(w249102 u m (β i) - w249102 u m (β' i))) := by
      funext m; simp only [lp, norm_div, hnorm]; rw [← Real.exp_sub]; congr 1; ring
    rw [this]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (w794384 i).1
  have hrel : ∀ m E i, mono (ρ.v885041 m E) (β i) = lp m i * mono (ρ.v885041 m E) (β' i) := by
    intro m E i
    simp only [lp]
    simp only [w708927]
    rw [(w794384 i).2]
    have h1 := w299708 (ρ.w427085 m) (β' i)
    have h2 := w335586 (∑ l, ((w927159 ρ.κ (β' i) l : ℚ) : ℂ) * (x0 m).2 l)
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h1 h2)]
    ring
  let Z := (Fin ρ.r → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ)
  let Ψ : Z → ℂ := fun z => w233421 (z.1, z.2.2, A.symm (v758983 s z.2.1))
  have hp0 : v758983 s (0 : Fin (N - s) → ℂ) = 0 := (w903322 s).map_zero
  have hΨ : AnalyticAt ℂ Ψ 0 := by
    refine AnalyticAt.comp_of_eq hΦ (w618743 (E := Z) (LinearMap.prod (LinearMap.fst ℂ _ _)
      (LinearMap.prod (LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)
        (A.symm.toLinearMap ∘ₗ w903322 s ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _))) 0) ?_
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show A.symm (v758983 s (0 : Fin (N - s) → ℂ)) = 0
    rw [hp0, map_zero]
  obtain ⟨Af, a, U, hinj, hU, w000881⟩ := hrep Ψ hΨ
  let w358770 := w248225 ρ r' lp w159769
  have hA2 : w668408 T w358770 S := hA
  let w749787 := w358770.W N
  let w061356 : w749787 → (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) :=
    fun w => (fun i => w.1 (Fin.castAdd r' i), fun i => w.1 (Fin.natAdd ρ.r i),
      w344057 s (A w.2.2), w.2.1)
  have w917961 : Tendsto w061356 (𝓝 0) (𝓝 0) := by
    have hcont : Continuous w061356 := by
      refine Continuous.prodMk (continuous_pi fun i => ?_) (Continuous.prodMk
        (continuous_pi fun i => ?_) (Continuous.prodMk ?_ ?_))
      · exact (continuous_apply _).comp continuous_fst
      · exact (continuous_apply _).comp continuous_fst
      · exact (continuous_pi fun k => continuous_apply _).comp
          (A.toLinearMap.continuous_of_finiteDimensional.comp (continuous_snd.comp continuous_snd))
      · exact continuous_fst.comp continuous_snd
    have h0 : w061356 0 = 0 := by
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
      show w344057 s (A 0) = 0
      rw [map_zero]; rfl
    have := hcont.tendsto 0
    rwa [h0] at this
  have w146387 := w756702 N ℓ T hT S ρ _ w694619 hA hD
  have w376242 := w756702 N ℓ T hT S w358770 _ w694619 hA2 (w917961.eventually w000881)
  refine ⟨r', lp, w159769, Af, a, U, hinj, fun q hq => (hU q hq).2, ?_⟩
  filter_upwards [w146387, w376242] with m h1 h2 x hx
  filter_upwards [h1 x hx, h2 x hx] with y hy1 hy2
  have hL : w061356 (w358770.arg m y) = (ρ.lam m, lp m, w344057 s (A y.1), ρ.v885041 m y.2) := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl)
    · exact Fin.append_left (ρ.lam m) (lp m) i
    · exact Fin.append_right (ρ.lam m) (lp m) i
  rw [hL] at hy2
  have w722886 := hy2 (hrel m y.2)
  rw [hy1]
  change w233421 (ρ.lam m, ρ.v885041 m y.2, A.symm (w580284 s (A y.1))) = _
  rw [← w085050]
  exact w722886

end

end w211692.F.w360380

namespace w211692.F.w360380

noncomputable section

open Filter Topology w211692.F

theorem w843575 (f : ℕ → ℂ) (h : ∀ᶠ m in w947202, ‖f m‖ ≤ 1) : ∃ c, Tendsto f w947202 (𝓝 c) := by
  have hK : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hle : ((Ultrafilter.map f (Filter.hyperfilter ℕ) : Ultrafilter ℂ) : Filter ℂ) ≤
      𝓟 (Metric.closedBall (0 : ℂ) 1) := by
    rw [Ultrafilter.coe_map, le_principal_iff]
    exact h.mono fun m hm => by simpa using hm
  obtain ⟨c, -, hc⟩ := hK.ultrafilter_le_nhds _ hle
  exact ⟨c, by rwa [Ultrafilter.coe_map] at hc⟩

theorem w862486 {T : ℕ → ℝ} (hT : Tendsto T w947202 atTop) (C : ℝ) :
    ∀ᶠ m in w947202, Real.exp (-w435135 T m) ≤ T m ^ (-C) := by
  filter_upwards [hT.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp hT).eventually_ge_atTop (max C 0)] with m hTm hl
  simp only [Function.comp_apply] at hl
  rw [Real.rpow_def_of_pos hTm, Real.exp_le_exp, w435135]
  have h1 : C ≤ Real.log (T m) := le_trans (le_max_left _ _) hl
  have h2 : 0 ≤ Real.log (T m) := le_trans (le_max_right _ _) hl
  nlinarith

theorem w128224 {β : Type} (Af : Finset β) (f : β → ℂ) :
    ∑ i : Fin Af.card, f ((Af.equivFin.symm i).1) = ∑ q ∈ Af, f q := by
  rw [← Finset.sum_coe_sort Af f]
  exact Equiv.sum_comp Af.equivFin.symm (fun x => f x.1)

theorem w006196 {ℓ : ℕ} (w525533 w607539 : Fin ℓ → ℚ) (E : Fin ℓ → ℂ) :
    ∑ l, (((w525533 - w607539) l : ℚ) : ℂ) * E l = ∑ l, ((w525533 l : ℚ) : ℂ) * E l - ∑ l, ((w607539 l : ℚ) : ℂ) * E l := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.sub_apply, Rat.cast_sub]; ring

theorem w365797 {ℓ : ℕ} (ρ : w478944 ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (β w564077 : Fin ρ.p →₀ ℕ) (a a0 : ℂ)
    (ha0 : a0 ≠ 0) :
    (a / a0) * (mono (ρ.c m) β / mono (ρ.c m) w564077) *
        w221971 (∑ l, (((w927159 ρ.κ β - w927159 ρ.κ w564077) l : ℚ) : ℂ) * E l) =
      a * mono (ρ.v885041 m E) β / (a0 * mono (ρ.v885041 m E) w564077) := by
  rw [w006196, w425063, w708927, w708927]
  have h1 := w299708 (ρ.w427085 m) w564077
  have h2 := w335586 (∑ i, ((w927159 ρ.κ w564077 i : ℚ) : ℂ) * E i)
  field_simp

theorem w667861 {N ℓ : ℕ} {T : ℕ → ℝ} {S : v623521 N ℓ} (ρ : w478944 ℓ) (α α0 : ℕ → ℂ)
    (β w564077 : Fin ρ.p →₀ ℕ) (hk : w927159 ρ.κ β ≠ w927159 ρ.κ w564077) (hα : ∀ᶠ m in w947202, α m ≠ 0)
    (hα0 : ∀ᶠ m in w947202, α0 m ≠ 0)
    (h1 : w662836 S (fun m x => ‖α m‖ * ‖mono (ρ.v885041 m x.2) β‖ ≤ ‖α0 m‖ * ‖mono (ρ.v885041 m x.2) w564077‖))
    (h2 : w662836 S (fun m x => Real.exp (-w435135 T m) * (‖α0 m‖ * ‖mono (ρ.v885041 m x.2) w564077‖) ≤
      ‖α m‖ * ‖mono (ρ.v885041 m x.2) β‖)) : w164883 T S := by
  refine ⟨w927159 ρ.κ β - w927159 ρ.κ w564077, sub_ne_zero.mpr hk, ?_⟩
  filter_upwards [hα, hα0, h1, h2] with m ha ha0 hm1 w304552
  set K1 := ‖α m‖ * ‖mono (ρ.c m) β‖ with hK1
  set K0 := ‖α0 m‖ * ‖mono (ρ.c m) w564077‖ with hK0
  have w822689 : 0 < K1 := mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr (w299708 (ρ.w427085 m) β))
  have w073118 : 0 < K0 := mul_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr (w299708 (ρ.w427085 m) w564077))
  refine ⟨(Real.log K1 - Real.log K0) / (2 * Real.pi), fun x hx => ?_⟩
  have e1 : ‖α m‖ * ‖mono (ρ.v885041 m x.2) β‖ =
      K1 * Real.exp (-(2 * Real.pi * (∑ i, ((w927159 ρ.κ β i : ℚ) : ℂ) * x.2 i).im)) := by
    rw [w708927, norm_mul, w682405, hK1]; ring
  have e0 : ‖α0 m‖ * ‖mono (ρ.v885041 m x.2) w564077‖ =
      K0 * Real.exp (-(2 * Real.pi * (∑ i, ((w927159 ρ.κ w564077 i : ℚ) : ℂ) * x.2 i).im)) := by
    rw [w708927, norm_mul, w682405, hK0]; ring
  have w923746 := hm1 x hx
  have w876272 := w304552 x hx
  rw [e1, e0] at w923746 w876272
  set D1 := (∑ i, ((w927159 ρ.κ β i : ℚ) : ℂ) * x.2 i).im
  set w109557 := (∑ i, ((w927159 ρ.κ w564077 i : ℚ) : ℂ) * x.2 i).im
  have hD : (∑ i, (((w927159 ρ.κ β - w927159 ρ.κ w564077) i : ℚ) : ℂ) * x.2 i).im = D1 - w109557 := by
    rw [w006196, Complex.sub_im]
  rw [hD]
  have l1 := Real.log_le_log (mul_pos w822689 (Real.exp_pos _)) w923746
  have w079641 := Real.log_le_log (mul_pos (Real.exp_pos _) (mul_pos w073118 (Real.exp_pos _))) w876272
  rw [Real.log_mul w822689.ne' (Real.exp_pos _).ne', Real.log_mul w073118.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp] at l1
  rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos w073118 (Real.exp_pos _)).ne',
    Real.log_mul w073118.ne' (Real.exp_pos _).ne', Real.log_mul w822689.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, Real.log_exp] at w079641
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have w189539 : 0 < 2 * Real.pi := by linarith
  have w859586 : 0 ≤ w435135 T m := by unfold w435135; positivity
  have hc : (Real.log K1 - Real.log K0) / (2 * Real.pi) * (2 * Real.pi) =
      Real.log K1 - Real.log K0 := div_mul_cancel₀ _ w189539.ne'
  set c := (Real.log K1 - Real.log K0) / (2 * Real.pi)
  have h3 : 0 ≤ D1 - w109557 - c := by nlinarith
  have h4 : (D1 - w109557 - c) * (2 * Real.pi) ≤ w435135 T m := by nlinarith
  rw [abs_le]
  constructor
  · linarith
  · nlinarith

end

end w211692.F.w360380

namespace w211692.F.w360380

noncomputable section

open Filter Topology w211692.F

theorem w877073 (w756702 : w174299) (w742729 : w459733) {N ℓ s : ℕ} {T : ℕ → ℝ} (hT : Tendsto T w947202 atTop)
    {S : v623521 N ℓ} {π : w478944 ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    {Φ : π.W N → ℂ} (hB : w524132 T S) (w694619 : Base T S) (w325102 : w184553 T S s π A P)
    (hΦ : AnalyticAt ℂ Φ 0) (hD : w153461 A s Φ) (hz : w662836 S (fun m x => Φ (π.arg m x) = 0))
    {Y : Type} (w042989 : Finset ((Fin (N - s) →₀ ℕ) × Y)) (st : (Fin (N - s) →₀ ℕ) × Y → ℂ)
    (V : (Fin (N - s) →₀ ℕ) × Y → (Fin (N - s) → ℂ) → ℂ)
    (hV : ∀ q ∈ w042989, ContinuousAt (V q) 0 ∧ V q 0 = 1)
    (hinj : Set.InjOn Prod.fst (w042989 : Set ((Fin (N - s) →₀ ℕ) × Y)))
    (hst : ∃ q ∈ w042989, st q ≠ 0)
    (w706694 : ∀ (c : Fin (N - s) → ℂ) (u : ℂ),
      Φ (0, 0, u • A.symm (v758983 s c)) = ∑ q ∈ w042989, st q * mono (u • c) q.1 * V q (u • c)) :
    ∃ S' : v623521 N ℓ, w538744 S' S ∧ w524132 T S' ∧ v298554 T S' (s + 1) := by
  classical
  let w957879 := w042989.filter (fun q => st q ≠ 0)
  have hAst : w957879.Nonempty := by
    obtain ⟨q, hq, h⟩ := hst; exact ⟨q, Finset.mem_filter.mpr ⟨hq, h⟩⟩
  let d := w957879.inf' hAst (fun q => v957260 q.1)
  have w484462 : ∀ q ∈ w042989, st q ≠ 0 → d ≤ v957260 q.1 := fun q hq h =>
    Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hq, h⟩)
  obtain ⟨qs, w603533, w940040⟩ := Finset.exists_mem_eq_inf' hAst (fun q => v957260 q.1)
  have w026990 : qs ∈ w042989 := (Finset.mem_filter.mp w603533).1
  have w519096 : st qs ≠ 0 := (Finset.mem_filter.mp w603533).2
  let w036667 := w042989.filter (fun q => v957260 q.1 = d)
  have w369266 : qs ∈ w036667 := Finset.mem_filter.mpr ⟨w026990, w940040.symm⟩
  let H : MvPolynomial (Fin (N - s)) ℂ := ∑ q ∈ w036667, MvPolynomial.monomial q.1 (st q)
  have hH : H ≠ 0 := by
    intro h
    have h1 := congrArg (fun q => q.coeff qs.1) h
    rw [MvPolynomial.coeff_zero] at h1
    simp only [H, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at h1
    rw [Finset.sum_eq_single_of_mem qs w369266] at h1
    · rw [if_pos rfl] at h1; exact w519096 h1
    · intro q hq w713276
      rw [if_neg]
      intro he
      exact w713276 (hinj (Finset.mem_filter.mp hq).1 w026990 he)
  have heval : ∀ c, MvPolynomial.eval c H = ∑ q ∈ w036667, st q * mono c q.1 := by
    intro c
    simp only [H, map_sum, MvPolynomial.eval_monomial]
    rfl
  let h : (Fin (N - s) → ℂ) → ℂ → ℂ := fun c u =>
    ∑ q ∈ w042989, st q * u ^ (v957260 q.1 - d) * mono c q.1 * V q (u • c)
  have hgh : ∀ c u, Φ (0, 0, u • A.symm (v758983 s c)) = u ^ d * h c u := by
    intro c u
    rw [w706694, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [w369510]
    by_cases hs0 : st q = 0
    · simp [hs0]
    · have hle := w484462 q hq hs0
      have : u ^ v957260 q.1 = u ^ d * u ^ (v957260 q.1 - d) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [this]; ring
  have w767044 : ∀ c, h c 0 = MvPolynomial.eval c H := by
    intro c
    rw [heval]
    simp only [h, zero_smul]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [(hV q hq).2, mul_one]
    by_cases w094685 : v957260 q.1 = d
    · rw [if_pos w094685, w094685, Nat.sub_self, pow_zero, mul_one]
    · rw [if_neg w094685]
      by_cases hlt : v957260 q.1 < d
      · have : st q = 0 := by
          by_contra w713276; exact absurd (w484462 q hq w713276) (by omega)
        simp [this]
      · have : v957260 q.1 - d ≠ 0 := by omega
        simp [zero_pow this]
  have hcont : ∀ c, ContinuousAt (h c) 0 := by
    intro c
    have : ∀ q ∈ w042989, ContinuousAt (fun u : ℂ => st q * u ^ (v957260 q.1 - d) * mono c q.1 *
        V q (u • c)) 0 := by
      intro q hq
      have w387345 : ContinuousAt (fun u : ℂ => u • c) 0 :=
        (continuous_id.smul continuous_const).continuousAt
      have hVc : ContinuousAt (fun u : ℂ => V q (u • c)) 0 :=
        ContinuousAt.comp_of_eq (hV q hq).1 w387345 (by simp)
      exact ((continuous_const.mul (continuous_pow _)).mul continuous_const).continuousAt.mul hVc
    exact tendsto_finsetSum w042989 this
  have hnz : ∀ c, MvPolynomial.eval c H ≠ 0 →
      ¬ (fun u : ℂ => Φ (0, 0, u • A.symm (v758983 s c))) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    intro c hc w000881
    have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), h c u ≠ 0 := (hcont c).eventually_ne (by rw [w767044]; exact hc)
    have h2 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), (Φ (0, 0, u • A.symm (v758983 s c)) = 0 ∧ h c u ≠ 0) ∧
        u ∈ ({0}ᶜ : Set ℂ) :=
      ((w000881.and h1).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := h2.exists
    rw [hgh] at hu1
    rcases mul_eq_zero.mp hu1 with h3 | h3
    · have h4 := h3
      simp only [pow_eq_zero_iff', ne_eq] at h4
      exact (Set.mem_compl_singleton_iff.mp hu3) h4.1
    · exact hu2 h3
  have w647923 : ∀ G : MvPolynomial (Fin (N - s)) ℂ, G ≠ 0 → ∃ c, MvPolynomial.eval c G ≠ 0 := by
    intro G hG
    by_contra hcon
    push Not at hcon
    exact hG (MvPolynomial.funext fun x => by rw [hcon x, map_zero])
  rcases Nat.eq_zero_or_pos d with w579870 | w372449
  · exfalso
    obtain ⟨c, hc⟩ := w647923 H hH
    have h0 : Φ 0 ≠ 0 := by
      have e : (0 : π.W N) = (0, 0, (0 : ℂ) • A.symm (v758983 s c)) := by rw [zero_smul]; rfl
      rw [e, hgh, w767044, w579870, pow_zero, one_mul]; exact hc
    exact w615784 w756702 hT hB w694619 w325102.2.1 hΦ.continuousAt h0 hz
  · have w094685 : qs.1 ≠ 0 := by
      intro he
      have : v957260 qs.1 = 0 := by rw [he]; simp [v957260]
      omega
    obtain ⟨k, -⟩ := Finsupp.ne_iff.mp w094685
    have hs : s < N := by have := k.isLt; omega
    let i0 : Fin (N - s) := ⟨0, by omega⟩
    have w311048 : MvPolynomial.X i0 * H ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero i0) hH
    obtain ⟨c, hc⟩ := w647923 _ w311048
    rw [map_mul, MvPolynomial.eval_X] at hc
    have hc0 : c i0 ≠ 0 := left_ne_zero_of_mul hc
    have w702812 : MvPolynomial.eval c H ≠ 0 := right_ne_zero_of_mul hc
    have hw0 : A (A.symm (v758983 s c)) ⟨s, hs⟩ ≠ 0 := by
      rw [LinearEquiv.apply_symm_apply]
      simp only [v758983, le_refl, dif_pos]
      convert hc0 using 2
      ext; simp [i0]
    have hw1 : ∀ i : Fin N, (i : ℕ) < s → A (A.symm (v758983 s c)) i = 0 := by
      intro i hi
      rw [LinearEquiv.apply_symm_apply]
      simp only [v758983]
      rw [dif_neg (by omega)]
    exact finish w756702 w742729 hT hB w694619 w325102 hΦ hD hz hs _ hw0 hw1 (hnz c w702812)

end

end w211692.F.w360380

namespace w211692.F.w360380

noncomputable section

open Filter Topology w211692.F

theorem v960740 (w756702 : w174299) (w742729 : w459733) (w539268 : w766113) {N ℓ s : ℕ} {T : ℕ → ℝ}
    (hT : Tendsto T w947202 atTop) {S : v623521 N ℓ} {π : w478944 ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)}
    {P : Fin s → π.W N → ℂ} {Φ : π.W N → ℂ} (hB : w524132 T S) (w694619 : Base T S)
    (w325102 : w184553 T S s π A P) (hz : w662836 S (fun m x => Φ (π.arg m x) = 0))
    {ρ : w478944 ℓ} (w627135 : v162585 ρ π) (hA : w668408 T ρ S) {r' : ℕ} {lp : ℕ → Fin r' → ℂ}
    (w159769 : Tendsto lp w947202 (𝓝 0)) {Af : Finset ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ))}
    {a : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → (Fin ρ.r → ℂ) × (Fin r' → ℂ) → ℂ}
    {U : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) →
      (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) → ℂ}
    (hU : ∀ q ∈ Af, AnalyticAt ℂ (U q) 0 ∧ U q 0 = 1)
    (hID : w662836 S (fun m x => ∀ᶠ y in 𝓝 x, Φ (π.arg m y) =
      ∑ q ∈ Af, a q (ρ.lam m, lp m) * mono (w344057 s (A y.1)) q.1 * mono (ρ.v885041 m y.2) q.2 *
        U q (ρ.lam m, lp m, w344057 s (A y.1), ρ.v885041 m y.2)))
    (w119390 : Finset ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ))) (w677801 : w119390 ⊆ Af)
    (q0 : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ)) (w190203 : q0 ∈ w119390)
    (w626069 : ∀ᶠ m in w947202, ∀ q ∈ w119390, a q (ρ.lam m, lp m) ≠ 0)
    (hAn : ∀ᶠ m in w947202, ∀ q ∈ Af, q ∉ w119390 → a q (ρ.lam m, lp m) = 0)
    (hmax : w662836 S (fun m x => ∀ q ∈ w119390, ‖a q (ρ.lam m, lp m)‖ * ‖mono (ρ.v885041 m x.2) q.2‖ ≤
      ‖a q0 (ρ.lam m, lp m)‖ * ‖mono (ρ.v885041 m x.2) q0.2‖))
    (w740289 : w662836 S (fun m x => ∀ q ∈ w119390, q.2 ≠ q0.2 →
      ‖a q (ρ.lam m, lp m)‖ * ‖mono (ρ.v885041 m x.2) q.2‖ <
        Real.exp (-w435135 T m) * (‖a q0 (ρ.lam m, lp m)‖ * ‖mono (ρ.v885041 m x.2) q0.2‖))) :
    ∃ S' : v623521 N ℓ, w538744 S' S ∧ w524132 T S' ∧ v298554 T S' (s + 1) := by
  classical
  let α : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℕ → ℂ := fun q m => a q (ρ.lam m, lp m)
  let w861394 := w119390.filter (fun q => q.2 = q0.2)
  let w050433 := w119390.filter (fun q => q.2 ≠ q0.2)
  have w713276 := w218367 hT hB
  let μ : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℕ → ℂ := fun q m =>
    if q ∈ w861394 then α q m / α q0 m else 0
  have w700477 : ∀ q, ∀ᶠ m in w947202, ‖μ q m‖ ≤ 1 := by
    intro q
    by_cases hq : q ∈ w861394
    · filter_upwards [hmax, w713276, w626069] with m hm w304552 w078760
      obtain ⟨x, hx⟩ := w304552
      have w004919 := (Finset.mem_filter.mp hq).1
      have w423175 := (Finset.mem_filter.mp hq).2
      have h1 := hm x hx q w004919
      rw [w423175] at h1
      have hM : 0 < ‖mono (ρ.v885041 m x.2) q0.2‖ := norm_pos_iff.mpr (w299708 (w624249 ρ m _) _)
      have h2 : ‖α q m‖ ≤ ‖α q0 m‖ := le_of_mul_le_mul_right h1 hM
      simp only [μ, if_pos hq, norm_div]
      exact div_le_one_of_le₀ h2 (norm_nonneg _)
    · exact Filter.Eventually.of_forall fun m => by simp [μ, if_neg hq]
  let st : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℂ := fun q => (w843575 (μ q) (w700477 q)).choose
  have hst : ∀ q, Tendsto (μ q) w947202 (𝓝 (st q)) := fun q => (w843575 (μ q) (w700477 q)).choose_spec
  let K := Af.card
  let qq : Fin K → (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) := fun i => (Af.equivFin.symm i).1
  have w985840 : ∀ i, qq i ∈ Af := fun i => (Af.equivFin.symm i).2
  let w446746 : ℕ → Fin K → ℂ := fun m i => μ (qq i) m - st (qq i)
  have hll : Tendsto w446746 w947202 (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i
    have := (hst (qq i)).sub_const (st (qq i))
    rwa [sub_self] at this
  let w201609 : ℕ → (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℂ := fun m q =>
    if q ∈ w050433 then (if α q m ≠ 0 ∧ α q0 m ≠ 0 then
      (α q m / α q0 m) * (mono (ρ.c m) q.2 / mono (ρ.c m) q0.2) else 1)
    else ((Real.exp (-w435135 T m) : ℝ) : ℂ)
  let w871030 : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → Fin ℓ → ℚ := fun q =>
    if q ∈ w050433 then w927159 ρ.κ q.2 - w927159 ρ.κ q0.2 else 0
  have hCf : ∀ m q, w201609 m q ≠ 0 := by
    intro m q
    simp only [w201609]
    split_ifs with h1 h2
    · exact mul_ne_zero (div_ne_zero h2.1 h2.2)
        (div_ne_zero (w299708 (ρ.w427085 m) _) (w299708 (ρ.w427085 m) _))
    · exact one_ne_zero
    · exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  let w468430 := w248225 ρ r' lp w159769
  let w099963 := w248225 w468430 K w446746 hll
  let w455392 := w763469 w099963 K (fun m i => w201609 m (qq i)) (fun i => w871030 (qq i)) (fun m i => hCf m (qq i))
  have w387345 : ∀ C : ℝ, w662836 S (fun m x => ∀ i : Fin K,
      ‖w201609 m (qq i) * w221971 (∑ l, ((w871030 (qq i) l : ℚ) : ℂ) * x.2 l)‖ ≤ T m ^ (-C)) := by
    intro C
    filter_upwards [w740289, w626069, w862486 hT C] with m hm w304552 w078760 x hx i
    by_cases hi : qq i ∈ w050433
    · have w004919 := (Finset.mem_filter.mp hi).1
      have w423175 := (Finset.mem_filter.mp hi).2
      have ha := w304552 _ w004919
      have ha0 := w304552 _ w190203
      have e : w201609 m (qq i) * w221971 (∑ l, ((w871030 (qq i) l : ℚ) : ℂ) * x.2 l) =
          α (qq i) m * mono (ρ.v885041 m x.2) (qq i).2 / (α q0 m * mono (ρ.v885041 m x.2) q0.2) := by
        simp only [w201609, w871030, if_pos hi]
        rw [if_pos (And.intro ha ha0)]
        exact w365797 ρ m x.2 _ _ _ _ ha0
      rw [e, norm_div, norm_mul, norm_mul]
      have hden : 0 < ‖α q0 m‖ * ‖mono (ρ.v885041 m x.2) q0.2‖ :=
        mul_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr (w299708 (w624249 ρ m _) _))
      rw [div_le_iff₀ hden]
      exact (hm x hx _ w004919 w423175).le.trans (mul_le_mul_of_nonneg_right w078760 hden.le)
    · simp only [w201609, w871030, if_neg hi, Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have : ‖w221971 0‖ = 1 := by simp [w221971]
      rw [this, mul_one]; exact w078760
  have hAF : w668408 T w455392 S := w674608 K _ _ _ (w565781 K w446746 hll (w565781 r' lp w159769 hA)) w387345
  have w229224 : ∀ m (y : X N ℓ) (k : Fin ρ.r), (w455392.arg m y).1 (Fin.castAdd K (Fin.castAdd r' k)) = ρ.lam m k := by
    intro m y k
    show Fin.append (Fin.append (ρ.lam m) (lp m)) (w446746 m) (Fin.castAdd K (Fin.castAdd r' k)) = _
    rw [Fin.append_left, Fin.append_left]
  have w809109 : ∀ m (y : X N ℓ) (k : Fin r'), (w455392.arg m y).1 (Fin.castAdd K (Fin.natAdd ρ.r k)) = lp m k := by
    intro m y k
    show Fin.append (Fin.append (ρ.lam m) (lp m)) (w446746 m) (Fin.castAdd K (Fin.natAdd ρ.r k)) = _
    rw [Fin.append_left, Fin.append_right]
  have w335936 : ∀ m (y : X N ℓ) (i : Fin K), (w455392.arg m y).1 (Fin.natAdd (ρ.r + r') i) = w446746 m i := by
    intro m y i
    show Fin.append (Fin.append (ρ.lam m) (lp m)) (w446746 m) (Fin.natAdd (ρ.r + r') i) = _
    rw [Fin.append_right]
  have cN : ∀ m (y : X N ℓ) (j : Fin ρ.p), (w455392.arg m y).2.1 (Fin.castAdd K j) = ρ.v885041 m y.2 j := by
    intro m y j
    show (w763469 w099963 K _ _ _).v885041 m y.2 (Fin.castAdd K j) = _
    rw [w641556]; exact Fin.append_left (w099963.v885041 m y.2) _ j
  have w879939 : ∀ m (y : X N ℓ) (i : Fin K), (w455392.arg m y).2.1 (Fin.natAdd ρ.p i) =
      w201609 m (qq i) * w221971 (∑ l, ((w871030 (qq i) l : ℚ) : ℂ) * y.2 l) := by
    intro m y i
    show (w763469 w099963 K _ _ _).v885041 m y.2 (Fin.natAdd ρ.p i) = _
    rw [w641556]; exact Fin.append_right (w099963.v885041 m y.2) _ i
  have w450839 : v162585 w455392 ρ := by
    refine ⟨fun z => (fun k => z.1 (Fin.castAdd K (Fin.castAdd r' k)),
      fun j => z.2 (Fin.castAdd K j)), ?_, rfl, ?_⟩
    · refine AnalyticAt.prod (w823431 fun k => ?_) (w823431 fun j => ?_)
      · exact w618743 (E := (Fin w455392.r → ℂ) × (Fin w455392.p → ℂ))
          (LinearMap.proj (Fin.castAdd K (Fin.castAdd r' k)) ∘ₗ LinearMap.fst ℂ _ _) 0
      · exact w618743 (E := (Fin w455392.r → ℂ) × (Fin w455392.p → ℂ))
          (LinearMap.proj (Fin.castAdd K j) ∘ₗ LinearMap.snd ℂ _ _) 0
    · refine Filter.Eventually.of_forall fun m E => ?_
      refine Prod.ext (funext fun k => (w229224 m (0, E) k).symm) (funext fun j => (cN m (0, E) j).symm)
  obtain ⟨P', w797048, -⟩ := w539268 N ℓ T hT S s w455392 π A P w325102 (w681917 ℓ w455392 ρ π w450839 w627135) hAF
  let w068082 : Fin K → w455392.W N → ℂ := fun i w =>
    if qq i ∈ w861394 then st (qq i) + w.1 (Fin.natAdd (ρ.r + r') i)
    else if qq i ∈ w050433 then w.2.1 (Fin.natAdd ρ.p i) else 0
  let w674619 : w455392.W N → (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) :=
    fun w => (fun k => w.1 (Fin.castAdd K (Fin.castAdd r' k)),
      fun k => w.1 (Fin.castAdd K (Fin.natAdd ρ.r k)), w344057 s (A w.2.2),
      fun j => w.2.1 (Fin.castAdd K j))
  let Φ' : w455392.W N → ℂ := fun w =>
    ∑ i : Fin K, w068082 i w * mono (w344057 s (A w.2.2)) (qq i).1 * U (qq i) (w674619 w)
  have w789946 : ∀ f : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℂ,
      ∑ i : Fin K, f (qq i) = ∑ q ∈ Af, f q := fun f => w128224 Af f
  have w745081 : AnalyticAt ℂ w674619 0 := by
    refine AnalyticAt.prod (w823431 fun k => ?_) (AnalyticAt.prod (w823431 fun k => ?_)
      (AnalyticAt.prod ?_ (w823431 fun j => ?_)))
    · exact w618743 (E := w455392.W N)
        (LinearMap.proj (Fin.castAdd K (Fin.castAdd r' k)) ∘ₗ LinearMap.fst ℂ _ _) 0
    · exact w618743 (E := w455392.W N)
        (LinearMap.proj (Fin.castAdd K (Fin.natAdd ρ.r k)) ∘ₗ LinearMap.fst ℂ _ _) 0
    · exact w618743 (E := w455392.W N)
        (w374171 s ∘ₗ A.toLinearMap ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
    · exact w618743 (E := w455392.W N)
        (LinearMap.proj (Fin.castAdd K j) ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
  have w718597 : w674619 0 = 0 := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    show w344057 s (A 0) = 0
    rw [map_zero]; rfl
  have w639430 : ∀ i : Fin K, AnalyticAt ℂ (fun w => U (qq i) (w674619 w)) 0 := fun i =>
    AnalyticAt.comp_of_eq (hU (qq i) (w985840 i)).1 w745081 w718597
  have hmono : ∀ α' : Fin (N - s) →₀ ℕ,
      AnalyticAt ℂ (fun w : w455392.W N => mono (w344057 s (A w.2.2)) α') 0 := fun α' =>
    w563747 (fun k => w618743 (E := w455392.W N) (LinearMap.proj k ∘ₗ w374171 s ∘ₗ A.toLinearMap ∘ₗ
      LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0) α'
  have w639332 : ∀ i, AnalyticAt ℂ (w068082 i) 0 := by
    intro i
    by_cases h1 : qq i ∈ w861394
    · have : w068082 i = fun w => st (qq i) + w.1 (Fin.natAdd (ρ.r + r') i) := by
        funext w; simp only [w068082, if_pos h1]
      rw [this]
      exact analyticAt_const.add (w618743 (E := w455392.W N)
        (LinearMap.proj (Fin.natAdd (ρ.r + r') i) ∘ₗ LinearMap.fst ℂ _ _) 0)
    · by_cases h2 : qq i ∈ w050433
      · have : w068082 i = fun w => w.2.1 (Fin.natAdd ρ.p i) := by
          funext w; simp only [w068082, if_neg h1, if_pos h2]
        rw [this]
        exact w618743 (E := w455392.W N)
          (LinearMap.proj (Fin.natAdd ρ.p i) ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
      · have : w068082 i = fun _ => 0 := by
          funext w; simp only [w068082, if_neg h1, if_neg h2]
        rw [this]; exact analyticAt_const
  have w947166 : AnalyticAt ℂ Φ' 0 :=
    Finset.analyticAt_fun_sum _ fun i _ => ((w639332 i).mul (hmono _)).mul (w639430 i)
  have w899734 : w153461 A s Φ' := by
    refine Filter.Eventually.of_forall fun w => ?_
    show Φ' w = Φ' (w.1, w.2.1, A.symm (w580284 s (A w.2.2)))
    simp only [Φ', w674619, w068082, LinearEquiv.apply_symm_apply, w505042]
  have w315276 : w662836 S (fun m x => ∀ᶠ y in 𝓝 x,
      Φ (π.arg m y) = α q0 m * mono (ρ.v885041 m y.2) q0.2 * Φ' (w455392.arg m y)) := by
    filter_upwards [hID, w626069, hAn] with m hm hm1 w304552 x hx
    filter_upwards [hm x hx] with y hy
    rw [hy]
    have w836411 : w674619 (w455392.arg m y) = (ρ.lam m, lp m, w344057 s (A y.1), ρ.v885041 m y.2) :=
      Prod.ext (funext fun k => w229224 m y k) (Prod.ext (funext fun k => w809109 m y k)
        (Prod.ext rfl (funext fun j => cN m y j)))
    have w679336 : ∀ i, w068082 i (w455392.arg m y) = (if qq i ∈ w861394 then μ (qq i) m else
        if qq i ∈ w050433 then w201609 m (qq i) * w221971 (∑ l, ((w871030 (qq i) l : ℚ) : ℂ) * y.2 l) else 0) := by
      intro i
      simp only [w068082, w335936, w879939, w446746]
      split_ifs <;> ring
    show _ = _ * ∑ i : Fin K, w068082 i (w455392.arg m y) * mono (w344057 s (A y.1)) (qq i).1 *
      U (qq i) (w674619 (w455392.arg m y))
    simp only [w679336, w836411]
    rw [← w789946, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha0 := hm1 q0 w190203
    have w646646 : mono (ρ.v885041 m y.2) q0.2 ≠ 0 := w299708 (w624249 ρ m _) _
    by_cases h1 : qq i ∈ w861394
    · have w423175 := (Finset.mem_filter.mp h1).2
      simp only [μ, α, if_pos h1]
      rw [w423175]
      field_simp
    · by_cases h2 : qq i ∈ w050433
      · have w004919 := (Finset.mem_filter.mp h2).1
        have ha := hm1 _ w004919
        simp only [if_neg h1, if_pos h2]
        have e : w201609 m (qq i) * w221971 (∑ l, ((w871030 (qq i) l : ℚ) : ℂ) * y.2 l) =
            α (qq i) m * mono (ρ.v885041 m y.2) (qq i).2 / (α q0 m * mono (ρ.v885041 m y.2) q0.2) := by
          simp only [w201609, w871030, if_pos h2]
          rw [if_pos (And.intro ha ha0)]
          exact w365797 ρ m y.2 _ _ _ _ ha0
        rw [e]
        simp only [α]
        field_simp
      · have hnA : qq i ∉ w119390 := by
          intro hA'
          by_cases h3 : (qq i).2 = q0.2
          · exact h1 (Finset.mem_filter.mpr ⟨hA', h3⟩)
          · exact h2 (Finset.mem_filter.mpr ⟨hA', h3⟩)
        have h0 := w304552 _ (w985840 i) hnA
        simp only [if_neg h1, if_neg h2]
        show a (qq i) (ρ.lam m, lp m) * _ * _ * _ = _
        rw [h0]; ring
  have hzero' : w662836 S (fun m x => Φ' (w455392.arg m x) = 0) := by
    filter_upwards [w315276, hz, w626069] with m h1 h2 h3 x hx
    have e := (h1 x hx).self_of_nhds
    rw [h2 x hx] at e
    have w183632 : α q0 m * mono (ρ.v885041 m x.2) q0.2 ≠ 0 :=
      mul_ne_zero (h3 q0 w190203) (w299708 (w624249 ρ m _) _)
    exact (mul_eq_zero.mp e.symm).resolve_left w183632
  have w820369 : Af.filter (fun q => q ∈ w861394) = w861394 := by
    rw [Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr ((Finset.filter_subset _ _).trans w677801)]
  have w706694 : ∀ (c : Fin (N - s) → ℂ) (u : ℂ), Φ' (0, 0, u • A.symm (v758983 s c)) =
      ∑ q ∈ w861394, st q * mono (u • c) q.1 * U q (0, 0, u • c, 0) := by
    intro c u
    have w326185 : w344057 s (A (u • A.symm (v758983 s c))) = u • c := by
      rw [map_smul, LinearEquiv.apply_symm_apply, w523088, w977319]
    have w818229 : w674619 (0, 0, u • A.symm (v758983 s c)) = (0, 0, u • c, 0) := by
      show ((fun k => (0 : Fin w455392.r → ℂ) (Fin.castAdd K (Fin.castAdd r' k)),
        fun k => (0 : Fin w455392.r → ℂ) (Fin.castAdd K (Fin.natAdd ρ.r k)),
        w344057 s (A (u • A.symm (v758983 s c))), fun j => (0 : Fin w455392.p → ℂ) (Fin.castAdd K j))) = _
      rw [w326185]; rfl
    have w922698 : ∀ j, ((0, 0, u • A.symm (v758983 s c)) : w455392.W N).1 j = 0 := fun j => rfl
    have hz2 : ∀ j, ((0, 0, u • A.symm (v758983 s c)) : w455392.W N).2.1 j = 0 := fun j => rfl
    rw [← w820369, Finset.sum_filter, ← w789946]
    show ∑ i : Fin K, w068082 i (0, 0, u • A.symm (v758983 s c)) *
      mono (w344057 s (A (u • A.symm (v758983 s c)))) (qq i).1 * U (qq i) (w674619 (0, 0, u • A.symm (v758983 s c))) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w326185, w818229]
    by_cases h1 : qq i ∈ w861394
    · simp only [w068082, if_pos h1]
      change (st (qq i) + 0) * _ * _ = _
      rw [add_zero]
    · by_cases h2 : qq i ∈ w050433
      · simp only [w068082, if_neg h1, if_pos h2]
        change (0 : ℂ) * _ * _ = _
        rw [zero_mul, zero_mul]
      · simp only [w068082, if_neg h1, if_neg h2, zero_mul]
  have hV : ∀ q ∈ w861394, ContinuousAt (fun t : Fin (N - s) → ℂ => U q (0, 0, t, 0)) 0 ∧
      U q (0, 0, 0, 0) = 1 := by
    intro q hq
    have w658768 : q ∈ Af := w677801 (Finset.mem_filter.mp hq).1
    have hc : Continuous (fun t : Fin (N - s) → ℂ =>
        ((0 : Fin ρ.r → ℂ), (0 : Fin r' → ℂ), t, (0 : Fin ρ.p → ℂ))) :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    exact ⟨ContinuousAt.comp_of_eq (hU q w658768).1.continuousAt hc.continuousAt rfl, (hU q w658768).2⟩
  have hinj : Set.InjOn Prod.fst (w861394 : Set ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ))) := by
    intro q hq q' hq' h
    exact Prod.ext h ((Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2.trans
      (Finset.mem_filter.mp (Finset.mem_coe.mp hq')).2.symm)
  have w496994 : q0 ∈ w861394 := Finset.mem_filter.mpr ⟨w190203, rfl⟩
  have w055818 : st q0 = 1 := by
    have h1 : μ q0 =ᶠ[w947202] fun _ => (1 : ℂ) := by
      filter_upwards [w626069] with m hm
      simp only [μ, if_pos w496994]
      exact div_self (hm q0 w190203)
    exact tendsto_nhds_unique (hst q0) (tendsto_const_nhds.congr' h1.symm)
  exact w877073 w756702 w742729 hT hB w694619 w797048 w947166 w899734 hzero' w861394 st
    (fun q t => U q (0, 0, t, 0)) hV hinj ⟨q0, w496994, by rw [w055818]; exact one_ne_zero⟩ w706694

end

end w211692.F.w360380

namespace w211692.F

noncomputable section

open Filter Topology w211692.F.w360380

theorem w316260 (w392273 : w367924) (w756702 : w174299) (w539268 : w766113) (w396003 : w647100) (w742729 : w459733) : w902830 := by
  intro w909961 N ℓ s T hT S π A P Φ hB w694619 w325102 hΦ hD w408410
  classical
  obtain ⟨-, w732960, -, -⟩ := w909961
  obtain ⟨ρ, w233421, x0, w627135, hA, w133111, hD1, w159239, hx0, hγ⟩ :=
    v746314 w392273 w396003 hT hB w325102.2.1 hΦ hD
  obtain ⟨r', lp, w159769, Af, a, U, hinj, hU, w248989⟩ := v537254 w756702 w732960 hT w694619 hA w133111 hD1 x0 hx0 hγ
  have hID : w662836 S (fun m x => ∀ᶠ y in 𝓝 x, Φ (π.arg m y) =
      ∑ q ∈ Af, a q (ρ.lam m, lp m) * mono (w344057 s (A y.1)) q.1 * mono (ρ.v885041 m y.2) q.2 *
        U q (ρ.lam m, lp m, w344057 s (A y.1), ρ.v885041 m y.2)) := by
    filter_upwards [w248989] with m hm x hx
    filter_upwards [hm x hx] with y hy
    rw [← w159239]; exact hy
  let α : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℕ → ℂ := fun q m => a q (ρ.lam m, lp m)
  let w119390 := Af.filter (fun q => ∀ᶠ m in w947202, α q m ≠ 0)
  have w626069 : ∀ᶠ m in w947202, ∀ q ∈ w119390, α q m ≠ 0 :=
    (Filter.eventually_all_finset w119390).mpr fun q hq => (Finset.mem_filter.mp hq).2
  have hAn : ∀ᶠ m in w947202, ∀ q ∈ Af, q ∉ w119390 → α q m = 0 := by
    refine (Filter.eventually_all_finset Af).mpr fun q hq => ?_
    by_cases h : q ∈ w119390
    · exact Filter.Eventually.of_forall fun m h' => absurd h h'
    · have h2 : ¬ ∀ᶠ m in w947202, α q m ≠ 0 := fun h3 => h (Finset.mem_filter.mpr ⟨hq, h3⟩)
      have h4 : ∀ᶠ m in (Filter.hyperfilter ℕ : Ultrafilter ℕ), ¬ (α q m ≠ 0) :=
        Ultrafilter.eventually_not.mpr h2
      exact h4.mono fun m hm _ => not_not.mp hm
  have w903777 : w119390.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    have w264725 : ∀ᶠ m in w947202, ∀ q ∈ Af, α q m = 0 :=
      hAn.mono fun m hm q hq => hm q hq (by rw [hE]; exact Finset.notMem_empty q)
    obtain ⟨m, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((w408410.and hID).and w264725).and (w218367 hT hB)).exists
    obtain ⟨x, hx⟩ := h4
    obtain ⟨y, hy1, hy2⟩ := ((h1 x hx).2.and_eventually (h2 x hx)).exists
    apply hy1
    rw [hy2]
    refine Finset.sum_eq_zero fun q hq => ?_
    have := h3 q hq
    simp only [α] at this
    rw [this, zero_mul, zero_mul, zero_mul]
  let σ : ℕ → X N ℓ → (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℝ := fun m x q =>
    ‖α q m‖ * ‖mono (ρ.v885041 m x.2) q.2‖
  let w459039 : {q // q ∈ w119390} → v623521 N ℓ := fun i m =>
    (S m).filter (fun x => ∀ q ∈ w119390, σ m x q ≤ σ m x i.1)
  have w954345 : ∀ᶠ m in w947202, ∀ x ∈ S m, ∃ i, x ∈ w459039 i m := Filter.Eventually.of_forall fun m x hx => by
    obtain ⟨q0, w190203, hmax⟩ := Finset.exists_max_image w119390 (σ m x) w903777
    exact ⟨⟨q0, w190203⟩, Finset.mem_filter.mpr ⟨hx, hmax⟩⟩
  obtain ⟨⟨q0, w190203⟩, S1, hS1, hB1, w052687⟩ := w742729 (X N ℓ) T hT S {q // q ∈ w119390} w459039 hB w954345
  have w388882 : w662836 S1 (fun m x => ∀ q ∈ w119390, σ m x q ≤ σ m x q0) :=
    Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (w052687 m hx)).2
  let w564785 : Option {q // q ∈ w119390} → v623521 N ℓ := fun o m => match o with
    | none => (S1 m).filter (fun x => ∀ q ∈ w119390, q.2 ≠ q0.2 →
        σ m x q < Real.exp (-w435135 T m) * σ m x q0)
    | some i => (S1 m).filter (fun x => i.1.2 ≠ q0.2 ∧
        Real.exp (-w435135 T m) * σ m x q0 ≤ σ m x i.1)
  have w337317 : ∀ᶠ m in w947202, ∀ x ∈ S1 m, ∃ o, x ∈ w564785 o m :=
    Filter.Eventually.of_forall fun m x hx => by
      by_cases h : ∃ q ∈ w119390, q.2 ≠ q0.2 ∧ Real.exp (-w435135 T m) * σ m x q0 ≤ σ m x q
      · obtain ⟨q, hq, h1, h2⟩ := h
        exact ⟨some ⟨q, hq⟩, Finset.mem_filter.mpr ⟨hx, h1, h2⟩⟩
      · refine ⟨none, Finset.mem_filter.mpr ⟨hx, fun q hq h2 => ?_⟩⟩
        by_contra h3
        exact h ⟨q, hq, h2, not_lt.mp h3⟩
  obtain ⟨o, w649985, hS2, w347809, w704002⟩ := w742729 (X N ℓ) T hT S1 (Option {q // q ∈ w119390}) w564785 hB1 w337317
  have hsub : w538744 w649985 S := fun m => (hS2 m).trans (hS1 m)
  cases o with
  | some i =>
    refine ⟨w649985, hsub, w347809, Or.inl ?_⟩
    have hi : w662836 w649985 (fun m x => i.1.2 ≠ q0.2 ∧ Real.exp (-w435135 T m) * σ m x q0 ≤ σ m x i.1) :=
      Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (w704002 m hx)).2
    have hne2 : i.1.2 ≠ q0.2 := by
      obtain ⟨m, hm⟩ := (w218367 hT w347809).exists
      obtain ⟨x, hx⟩ := hm
      exact (Finset.mem_filter.mp (w704002 m hx)).2.1
    have hk : w927159 ρ.κ i.1.2 ≠ w927159 ρ.κ q0.2 := fun heq =>
      hne2 (hinj ⟨i.1, (Finset.filter_subset _ Af) i.2, rfl⟩ ⟨q0, (Finset.filter_subset _ Af) w190203, rfl⟩ heq)
    exact w667861 ρ (α i.1) (α q0) i.1.2 q0.2 hk (w626069.mono fun m hm => hm _ i.2)
      (w626069.mono fun m hm => hm _ w190203)
      (w251443 (w758804 w388882 hS2) fun m x h => h _ i.2)
      (w251443 hi fun m x h => h.2)
  | none =>
    have w740289 : w662836 w649985 (fun m x => ∀ q ∈ w119390, q.2 ≠ q0.2 →
        σ m x q < Real.exp (-w435135 T m) * σ m x q0) :=
      Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (w704002 m hx)).2
    obtain ⟨η, hη, w242119⟩ := w694619
    have w346051 : w184553 T w649985 s π A P := ⟨w325102.1, fun C => w758804 (w325102.2.1 C) hsub,
      fun j => ⟨(w325102.2.2 j).1, (w325102.2.2 j).2.1, (w325102.2.2 j).2.2.1,
        w758804 (w325102.2.2 j).2.2.2 hsub⟩⟩
    obtain ⟨w831177, h3, w789047, w828013⟩ := v960740 w756702 w742729 w539268 hT w347809 ⟨η, hη, w758804 w242119 hsub⟩ w346051
      (w251443 (w758804 w408410 hsub) fun m x h => h.1) w627135 (fun C => w758804 (hA C) hsub) w159769 hU
      (w758804 hID hsub) w119390 (Finset.filter_subset _ _) q0 w190203 w626069 hAn (w758804 w388882 hS2) w740289
    exact ⟨w831177, fun m => (h3 m).trans (hsub m), w789047, Or.inr w828013⟩

end

end w211692.F
