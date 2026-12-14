import P.M40516

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.F

namespace v288449

noncomputable section

open Filter Topology
open scoped ContDiff

theorem w805617 {N ℓ : ℕ} (π : w478944 ℓ) (m : ℕ) (y : X N ℓ) :
    AnalyticAt ℂ (fun y' : X N ℓ => π.arg m y') y := by
  unfold w478944.arg w478944.v885041 w221971
  have w721131 : ∀ i : Fin ℓ, AnalyticAt ℂ (fun y' : X N ℓ => y'.2 i) y := fun i =>
    ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℂ (Fin N → ℂ) (Fin ℓ → ℂ))).analyticAt y
  refine analyticAt_const.prod ((AnalyticAt.pi fun j => ?_).prod analyticAt_fst)
  refine analyticAt_const.mul (AnalyticAt.cexp' (analyticAt_const.mul ?_))
  exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (w721131 i)

theorem w604723 {N ℓ : ℕ} (π : w478944 ℓ) (m : ℕ) (y : X N ℓ) :
    DifferentiableAt ℂ (fun y' : X N ℓ => π.arg m y') y :=
  (w805617 π m y).differentiableAt

def w596062 {N ℓ : ℕ} (π : w478944 ℓ) (Q : π.W N → ℂ) (v : X N ℓ) (w : π.W N) : ℂ :=
  fderiv ℂ Q w ((0 : Fin π.r → ℂ),
    (fun j => w.2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)), v.1)

theorem w216767 {N ℓ : ℕ} (π : w478944 ℓ) (m : ℕ) (y v : X N ℓ) :
    HasDerivAt (fun u : ℂ => π.arg m (y + u • v))
      (((0 : Fin π.r → ℂ), (fun j => π.v885041 m y.2 j *
        (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)), v.1) : π.W N) 0 := by
  show HasDerivAt (fun u : ℂ => (π.lam m, π.v885041 m (y + u • v).2, (y + u • v).1)) _ 0
  refine (hasDerivAt_const (0 : ℂ) (π.lam m)).prodMk (HasDerivAt.prodMk ?_ ?_)
  · rw [hasDerivAt_pi]
    intro j
    have w745081 : ∀ u : ℂ, π.v885041 m (y + u • v).2 j =
        π.c m j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (∑ l, ((π.κ j l : ℚ) : ℂ) * y.2 l)
          + u * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)) := by
      intro u
      simp only [w478944.v885041, w221971, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      congr 2
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h := ((((hasDerivAt_id (0 : ℂ)).mul_const
      (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)).const_add
      (2 * (Real.pi : ℂ) * Complex.I * (∑ l, ((π.κ j l : ℚ) : ℂ) * y.2 l))).cexp).const_mul
      (π.c m j)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall w745081)
    simp [w478944.v885041, w221971]
    ring
  · simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v.1).const_add y.1

theorem w821105 {N ℓ : ℕ} (π : w478944 ℓ) (m : ℕ) (Q : π.W N → ℂ) (y v : X N ℓ)
    (hQ : DifferentiableAt ℂ Q (π.arg m y)) :
    fderiv ℂ (fun y' => Q (π.arg m y')) y v = w596062 π Q v (π.arg m y) := by
  have hd : DifferentiableAt ℂ (fun y' => Q (π.arg m y')) y :=
    hQ.comp y (w604723 π m y)
  have w706694 : HasDerivAt (fun u : ℂ => y + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
  have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 w706694 (by simp)
  have h2 := hQ.hasFDerivAt.comp_hasDerivAt_of_eq 0 (w216767 π m y v) (by simp)
  exact h1.unique h2

theorem w232658 {N ℓ : ℕ} (π : w478944 ℓ) (Q : π.W N → ℂ) (v1 : Fin N → ℂ) (w : π.W N) :
    w596062 π Q (v1, 0) w = fderiv ℂ Q w (0, 0, v1) := by
  unfold w596062
  congr 1
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  rfl

theorem w054465 {N ℓ : ℕ} (π : w478944 ℓ) (Q : π.W N → ℂ) (v : X N ℓ) (hQ : AnalyticAt ℂ Q 0) :
    AnalyticAt ℂ (w596062 π Q v) 0 := by
  have h1 : AnalyticAt ℂ (fderiv ℂ Q) 0 := hQ.fderiv
  have h2 : AnalyticAt ℂ (fun w : π.W N => ((0 : Fin π.r → ℂ),
      (fun j => w.2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)),
        v.1)) 0 := by
    refine analyticAt_const.prod ((AnalyticAt.pi fun j => ?_).prod analyticAt_const)
    exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin π.p => ℂ) j).comp
      ((ContinuousLinearMap.fst ℂ (Fin π.p → ℂ) (Fin N → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin π.r → ℂ) ((Fin π.p → ℂ) × (Fin N → ℂ))))).analyticAt _).mul
        analyticAt_const
  have h3 := (ContinuousLinearMap.id ℂ (π.W N →L[ℂ] ℂ)).analyticAt_bilinear
    (fderiv ℂ Q 0, ((0 : Fin π.r → ℂ),
      (fun j => (0 : π.W N).2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)),
        v.1))
  exact AnalyticAt.comp (f := fun w : π.W N => (fderiv ℂ Q w, ((0 : Fin π.r → ℂ),
      (fun j => w.2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)),
        v.1))) h3 (h1.prod h2)

theorem w041584 {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T w947202 atTop) (S : v623521 N ℓ) (π : w478944 ℓ)
    (hB : Base T S) (hA : w668408 T π S) {U : Set (π.W N)} (hU : U ∈ 𝓝 (0 : π.W N)) :
    w662836 S (fun m x => π.arg m x ∈ U) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨η, hη, w242119⟩ := hB
  have w857782 : Tendsto (fun m => T m ^ (-η)) w947202 (𝓝 0) := (tendsto_rpow_neg_atTop hη).comp hT
  have w944431 : Tendsto (fun m => T m ^ (-(1 : ℝ))) w947202 (𝓝 0) :=
    (tendsto_rpow_neg_atTop one_pos).comp hT
  filter_upwards [w242119, hA 1, π.w378891 (Metric.ball_mem_nhds 0 hε), w857782 (Iio_mem_nhds hε),
    w944431 (Iio_mem_nhds hε)] with m hm1 w304552 w078760 w220255 w390114 x hx
  have h3 : ‖π.lam m‖ < ε := by simpa using w078760
  have h4 : T m ^ (-η) < ε := w220255
  have h5 : T m ^ (-(1 : ℝ)) < ε := w390114
  apply hball
  rw [mem_ball_zero_iff]
  simp only [w478944.arg, Prod.norm_def]
  exact max_lt h3 (max_lt ((w304552 x hx).trans_lt h5) ((hm1 x hx).trans_lt h4))

theorem w186665 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j k : ℕ) (hkj : k < j)
    (Q : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ)
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (w578199 : ∀ᶠ w' in 𝓝 w, Q w' = Q (w'.1, w'.2.1, A.symm (w580284 j (A w'.2.2))))
    (hQ : DifferentiableAt ℂ Q w) :
    fderiv ℂ Q w (0, 0, A.symm (w626790 N k)) = 0 := by
  set v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) := (0, 0, A.symm (w626790 N k)) with w573381
  have w706694 : HasDerivAt (fun u : ℂ => w + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add w
  have h1 := hQ.hasFDerivAt.comp_hasDerivAt_of_eq 0 w706694 (by simp)
  have w036682 : ∀ u : ℂ, w580284 j (A (w + u • v).2.2) = w580284 j (A w.2.2) := by
    intro u
    funext i
    simp only [w580284, w573381, Prod.snd_add, Prod.smul_snd, map_add, map_smul,
      LinearEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply, w626790, smul_eq_mul]
    split_ifs with h1 h2 <;> first | rfl | omega | simp
  have hc : Tendsto (fun u : ℂ => w + u • v) (𝓝 0) (𝓝 w) := by
    simpa using w706694.continuousAt.tendsto
  have w000881 : (fun u : ℂ => Q (w + u • v)) =ᶠ[𝓝 0] fun _ => Q w := by
    filter_upwards [hc.eventually w578199] with u hu
    rw [hu, w036682 u, w578199.self_of_nhds]
    simp [w573381]
  have h2 : HasDerivAt (fun u : ℂ => Q (w + u • v)) 0 0 :=
    (hasDerivAt_const (0 : ℂ) (Q w)).congr_of_eventuallyEq w000881
  exact h1.unique h2

theorem w852085 {N ℓ s : ℕ} (π : w478944 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (m : ℕ) (x : X N ℓ)
    (hd : ∀ j, DifferentiableAt ℂ (P j) (π.arg m x))
    (w578199 : ∀ j : Fin s, ∀ᶠ w' in 𝓝 (π.arg m x),
      P j w' = P j (w'.1, w'.2.1, A.symm (w580284 (j : ℕ) (A w'.2.2)))) :
    w141201 π A P m x = ∏ j, fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (w626790 N j)) := by
  have w023342 : ∀ j k : Fin s, fderiv ℂ (w390683 π P m j) x (w059238 A k) =
      fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (w626790 N k)) := by
    intro j k
    rw [show w390683 π P m j = fun y => P j (π.arg m y) from rfl, w821105 π m (P j) x _ (hd j)]
    exact w232658 π (P j) _ _
  unfold w141201
  rw [Matrix.det_of_isUpperTriangular]
  · simp only [Matrix.of_apply, w023342]
  · intro j k hkj
    simp only [Matrix.of_apply, w023342]
    exact w186665 A j k (by simpa using hkj) (P j) _ (w578199 j) (hd j)

def w124851 {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) :
    X N ℓ →ₗ[ℂ] (w953077 N s ℓ → ℂ) where
  toFun := w447645 A s
  map_add' z z' := by funext i; cases i <;> simp [w447645]
  map_smul' c z := by funext i; cases i <;> simp [w447645]

theorem w895002 {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (z : X N ℓ) :
    w124851 A s z = w447645 A s z := rfl

theorem w706897 {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (z z' : X N ℓ) :
    w447645 A s (z - z') = w447645 A s z - w447645 A s z' :=
  map_sub (w124851 A s) z z'

theorem w518372 {N ℓ s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (i : w953077 N s ℓ) :
    w447645 A s (w838461 A s i) = Pi.single i 1 := by
  funext i'
  cases i with
  | inl k =>
    cases i' with
    | inl k' =>
      simp only [w447645, w838461, Sum.elim_inl, LinearEquiv.apply_symm_apply, w626790, Pi.single_apply,
        Sum.inl.injEq]
      by_cases hk : k' = k
      · subst hk; simp
      · rw [if_neg hk, if_neg]
        intro h
        apply hk
        ext
        omega
    | inr l => simp [w447645, w838461]
  | inr l =>
    cases i' with
    | inl k' => simp [w447645, w838461]
    | inr l' => simp [w447645, w838461, w626790, Pi.single_apply, Fin.ext_iff]

theorem w546601 {N ℓ s : ℕ} (hs : s ≤ N) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (d : X N ℓ)
    (hd : w447645 A s d = 0) : ∃ c : Fin s → ℂ, d = ∑ k : Fin s, c k • w059238 (ℓ := ℓ) A k := by
  have h2 : d.2 = 0 := by funext l; exact congrFun hd (Sum.inr l)
  have h1 : ∀ i : Fin N, s ≤ (i : ℕ) → A d.1 i = 0 := by
    intro i hi
    have := congrFun hd (Sum.inl ⟨i - s, by omega⟩)
    simp only [w447645, Sum.elim_inl, Pi.zero_apply] at this
    convert this using 2
    ext
    simp only
    omega
  refine ⟨fun k => A d.1 ⟨k, by omega⟩, ?_⟩
  ext1
  · apply A.injective
    simp only [Prod.fst_sum, Prod.smul_fst, w059238, map_sum, map_smul, LinearEquiv.apply_symm_apply]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, w626790, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hi : (i : ℕ) < s
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro k _ hk
        rw [if_neg]
        intro h
        exact hk (Fin.ext h.symm)
      · simp
    · rw [h1 i (by omega), Finset.sum_eq_zero]
      intro k _
      rw [if_neg]
      have := k.isLt
      omega
  · simp [h2, w059238, Prod.snd_sum]

theorem w903230 {V : Type} [AddCommGroup V] [Module ℂ V] {s : ℕ} (h : V →ₗ[ℂ] ℂ)
    (L : Fin s → V →ₗ[ℂ] ℂ) (u : Fin s → V) (v0 w : V) (c : Fin s → ℂ)
    (w573381 : v0 = w - ∑ k, c k • u k) (hw : ∀ j, L j w = 0) :
    (Matrix.of fun a b : Option (Fin s) =>
      a.elim (h (b.elim v0 u)) fun j => L j (b.elim v0 u)).det =
      h w * (Matrix.of fun j k : Fin s => L j (u k)).det := by
  classical
  let M₀ : Matrix (Option (Fin s)) (Option (Fin s)) ℂ :=
    Matrix.of fun a b => a.elim (h (b.elim w u)) fun j => L j (b.elim w u)
  let B : Matrix (Option (Fin s)) (Option (Fin s)) ℂ :=
    Matrix.of fun b' b => b.elim (b'.elim 1 fun k => -c k) fun k => if b' = some k then 1 else 0
  have hM : (Matrix.of fun a b : Option (Fin s) =>
      a.elim (h (b.elim v0 u)) fun j => L j (b.elim v0 u)) = M₀ * B := by
    ext a b
    simp only [Matrix.mul_apply, M₀, B, Matrix.of_apply, Fintype.sum_option]
    cases a <;> cases b <;>
      simp [w573381, map_sum, map_smul, Finset.sum_neg_distrib, mul_comm, sub_eq_add_neg]
  have hB : B.det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self (finSuccEquiv s) B, Matrix.det_succ_row_zero,
      Fin.sum_univ_succ]
    have hsub : ((B.submatrix (finSuccEquiv s) (finSuccEquiv s)).submatrix Fin.succ
        (Fin.succAbove 0)) = 1 := by
      ext i j
      simp [B, Matrix.one_apply]
    rw [hsub]
    simp [B]
  have w140021 : M₀.det = h w * (Matrix.of fun j k : Fin s => L j (u k)).det := by
    rw [← Matrix.det_submatrix_equiv_self (finSuccEquiv s) M₀, Matrix.det_succ_column_zero,
      Fin.sum_univ_succ]
    have hsub : ((M₀.submatrix (finSuccEquiv s) (finSuccEquiv s)).submatrix (Fin.succAbove 0)
        Fin.succ) = Matrix.of fun j k : Fin s => L j (u k) := by
      ext i j
      simp [M₀]
    rw [hsub]
    simp [M₀, hw]
  rw [hM, Matrix.det_mul, hB, mul_one, w140021]

theorem w368651 {N ℓ s : ℕ} (π : w478944 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (hs : s ≤ N) (m : ℕ) (x : X N ℓ)
    (hP : ∀ j, AnalyticAt ℂ (P j) (π.arg m x)) (w512847 : ∀ j, P j (π.arg m x) = 0)
    (w513829 : w141201 π A P m x ≠ 0) :
    ∃ Ψ : (w953077 N s ℓ → ℂ) → X N ℓ, AnalyticAt ℂ Ψ 0 ∧ Ψ 0 = x ∧
        Function.Injective (fderiv ℂ Ψ 0) ∧
        (∀ᶠ y in 𝓝 0, Ψ y ∈ w381933 π P m ∧ w447645 A s (Ψ y) = w447645 A s x + y) ∧
        ∀ (h : X N ℓ →ₗ[ℂ] ℂ) (i : w953077 N s ℓ), ∀ᶠ y in 𝓝 0,
          fderiv ℂ (fun y' => h (Ψ y')) y (Pi.single i 1) * w141201 π A P m (Ψ y) =
            w979870 π A P h m i (Ψ y) := by
  classical
  have w769764 : ∀ j, AnalyticAt ℂ (w390683 π P m j) x := fun j => (hP j).comp (w805617 π m x)
  let w932599 : X N ℓ →L[ℂ] (w953077 N s ℓ → ℂ) := LinearMap.toContinuousLinearMap (w124851 A s)
  have w532205 : ∀ z, w932599 z = w447645 A s z := fun z => rfl
  let F : X N ℓ → (Fin s → ℂ) × (w953077 N s ℓ → ℂ) := fun z => (fun j => w390683 π P m j z, w932599 z)
  have w517647 : ∀ z, F z = (fun j => w390683 π P m j z, w447645 A s z) := fun z => rfl
  have hFa : AnalyticAt ℂ F x := (AnalyticAt.pi w769764).prod (w932599.analyticAt x)
  let F' : X N ℓ →L[ℂ] (Fin s → ℂ) × (w953077 N s ℓ → ℂ) :=
    (ContinuousLinearMap.pi fun j => fderiv ℂ (w390683 π P m j) x).prod w932599
  have hF' : HasFDerivAt F F' x :=
    (hasFDerivAt_pi.2 fun j => (w769764 j).differentiableAt.hasFDerivAt).prodMk w932599.hasFDerivAt
  have w347918 : ∀ v : X N ℓ, w447645 A s v = 0 → (∀ j, fderiv ℂ (w390683 π P m j) x v = 0) → v = 0 := by
    intro v hb hj
    obtain ⟨c, hd⟩ := w546601 hs A v hb
    have w495259 : Matrix.mulVec (Matrix.of fun j k : Fin s => fderiv ℂ (w390683 π P m j) x (w059238 A k)) c = 0 := by
      funext j
      have := hj j
      rw [hd] at this
      simp only [map_sum, map_smul, smul_eq_mul] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hc0 := Matrix.eq_zero_of_mulVec_eq_zero w513829 w495259
    rw [hd, hc0]
    simp
  have hinj : Function.Injective (F' : X N ℓ →ₗ[ℂ] (Fin s → ℂ) × (w953077 N s ℓ → ℂ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v w573381
    simp only [ContinuousLinearMap.coe_coe, F', ContinuousLinearMap.prod_apply,
      Prod.mk_eq_zero] at w573381
    exact w347918 v w573381.2 fun j => congrFun w573381.1 j
  have hdim : Module.finrank ℂ (X N ℓ) =
      Module.finrank ℂ ((Fin s → ℂ) × (w953077 N s ℓ → ℂ)) := by
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Fintype.card_sum]
    omega
  let e : X N ℓ ≃L[ℂ] (Fin s → ℂ) × (w953077 N s ℓ → ℂ) :=
    (LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv
  have he : (e : X N ℓ →L[ℂ] (Fin s → ℂ) × (w953077 N s ℓ → ℂ)) = F' := by
    exact ContinuousLinearMap.ext fun v => rfl
  have w826622 : HasFDerivAt F (e : X N ℓ →L[ℂ] (Fin s → ℂ) × (w953077 N s ℓ → ℂ)) x := he ▸ hF'
  have hFc : ContDiffAt ℂ ω F x := hFa.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let G := hFc.localInverse w826622 hn
  have w292498 : AnalyticAt ℂ G (F x) := (hFc.to_localInverse w826622 hn).analyticAt
  have w860779 : G (F x) = x := hFc.localInverse_apply_image w826622 hn
  have w793207 : ∀ᶠ q in 𝓝 (F x), F (G q) = q :=
    (hFc.hasStrictFDerivAt' w826622 hn).eventually_right_inverse
  let Ψ : (w953077 N s ℓ → ℂ) → X N ℓ := fun y => G (F x + ((0 : Fin s → ℂ), y))
  have w644548 : F x = ((0 : Fin s → ℂ), w447645 A s x) := by
    rw [w517647]
    congr 1
    funext j
    exact w512847 j
  have w459568 : Tendsto (fun y : w953077 N s ℓ → ℂ => F x + ((0 : Fin s → ℂ), y)) (𝓝 0) (𝓝 (F x)) := by
    have : Continuous (fun y : w953077 N s ℓ → ℂ => F x + ((0 : Fin s → ℂ), y)) := by fun_prop
    have h := this.tendsto 0
    rwa [Prod.mk_zero_zero, add_zero] at h
  have w753814 : AnalyticAt ℂ Ψ 0 := by
    have hc : AnalyticAt ℂ (fun y : w953077 N s ℓ → ℂ => F x + ((0 : Fin s → ℂ), y)) 0 :=
      analyticAt_const.add (analyticAt_const.prod analyticAt_id)
    exact AnalyticAt.comp_of_eq w292498 hc (by simp)
  have w358223 : Ψ 0 = x := by
    show G (F x + ((0 : Fin s → ℂ), (0 : w953077 N s ℓ → ℂ))) = x
    rw [Prod.mk_zero_zero, add_zero]
    exact w860779
  have w153289 : ∀ᶠ y in 𝓝 (0 : w953077 N s ℓ → ℂ), F (Ψ y) = ((0 : Fin s → ℂ), w447645 A s x + y) := by
    filter_upwards [w459568.eventually w793207] with y hy
    show F (G (F x + ((0 : Fin s → ℂ), y))) = _
    rw [hy, w644548]
    simp
  have w104645 : ∀ᶠ z in 𝓝 x, ∀ j, AnalyticAt ℂ (w390683 π P m j) z :=
    eventually_all.2 fun j => (w769764 j).eventually_analyticAt
  have w906850 : Tendsto Ψ (𝓝 0) (𝓝 x) := by
    have := w753814.continuousAt.tendsto
    rwa [w358223] at this
  have w197245 : ∀ᶠ y in 𝓝 (0 : w953077 N s ℓ → ℂ), ∀ v, w447645 A s (fderiv ℂ Ψ y v) = v ∧
      ∀ j, fderiv ℂ (w390683 π P m j) (Ψ y) (fderiv ℂ Ψ y v) = 0 := by
    filter_upwards [w153289.eventually_nhds, w753814.eventually_analyticAt, w906850.eventually w104645]
      with y hy hya w726112 v
    have w590547 := hya.differentiableAt
    constructor
    · have h1 : (fun y' => w932599 (Ψ y')) =ᶠ[𝓝 y] fun y' => w447645 A s x + y' := by
        filter_upwards [hy] with y' hy'
        rw [w517647] at hy'
        exact congrArg Prod.snd hy'
      have h2 := h1.fderiv_eq (𝕜 := ℂ)
      have h3 : HasFDerivAt (fun y' => w932599 (Ψ y')) (w932599.comp (fderiv ℂ Ψ y)) y :=
        w932599.hasFDerivAt.comp y w590547.hasFDerivAt
      rw [h3.fderiv, fderiv_const_add, fderiv_fun_id] at h2
      simpa [w532205] using congrArg (fun L => L v) h2
    · intro j
      have h1 : (fun y' => w390683 π P m j (Ψ y')) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hy] with y' hy'
        rw [w517647] at hy'
        exact congrFun (congrArg Prod.fst hy') j
      have h2 := h1.fderiv_eq (𝕜 := ℂ)
      have h3 : HasFDerivAt (fun y' => w390683 π P m j (Ψ y'))
          ((fderiv ℂ (w390683 π P m j) (Ψ y)).comp (fderiv ℂ Ψ y)) y :=
        (w726112 j).differentiableAt.hasFDerivAt.comp y w590547.hasFDerivAt
      rw [h3.fderiv, fderiv_const_apply] at h2
      simpa using congrArg (fun L => L v) h2
  refine ⟨Ψ, w753814, w358223, ?_, ?_, ?_⟩
  · intro v v' w920957
    have h1 := (w197245.self_of_nhds v).1
    have h2 := (w197245.self_of_nhds v').1
    rw [← h1, ← h2, w920957]
  · filter_upwards [w153289] with y hy
    rw [w517647] at hy
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hy
    exact ⟨fun j => congrFun h1 j, h2⟩
  · intro h i
    filter_upwards [w197245, w753814.eventually_analyticAt] with y hy hya
    have hb := (hy (Pi.single i 1)).1
    have hP0 := (hy (Pi.single i 1)).2
    have hL : fderiv ℂ (fun y' => h (Ψ y')) y (Pi.single i 1) = h (fderiv ℂ Ψ y (Pi.single i 1)) := by
      have h3 : HasFDerivAt (fun y' => h (Ψ y'))
          ((LinearMap.toContinuousLinearMap h).comp (fderiv ℂ Ψ y)) y :=
        (LinearMap.toContinuousLinearMap h).hasFDerivAt.comp y hya.differentiableAt.hasFDerivAt
      rw [h3.fderiv]
      rfl
    obtain ⟨c, hc⟩ := w546601 hs A (fderiv ℂ Ψ y (Pi.single i 1) - w838461 A s i)
      (by rw [w706897, hb, w518372, sub_self])
    rw [hL]
    exact (w903230 h (fun j => (fderiv ℂ (w390683 π P m j) (Ψ y) : X N ℓ →ₗ[ℂ] ℂ))
      (fun k => w059238 A k) (w838461 A s i) (fderiv ℂ Ψ y (Pi.single i 1)) c
      (by rw [← hc, sub_sub_cancel]) hP0).symm

end

end v288449

open Filter Topology

theorem w658288 : w870233 := by
  intro N ℓ s T hT S π A P hB w600426
  obtain ⟨hs, w223311, hP⟩ := w600426
  have hU : {w : π.W N | ∀ j, AnalyticAt ℂ (P j) w ∧ ∀ᶠ w' in 𝓝 w,
      P j w' = P j (w'.1, w'.2.1, A.symm (w580284 (j : ℕ) (A w'.2.2)))} ∈ 𝓝 (0 : π.W N) :=
    eventually_all.2 fun j =>
      ((hP j).1.eventually_analyticAt).and (Filter.Eventually.eventually_nhds (hP j).2.1)
  have w408410 := v288449.w041584 T hT S π hB w223311 hU
  have w216720 : w662836 S (fun m x => ∀ j, P j (π.arg m x) = 0 ∧
      fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (w626790 N j)) ≠ 0) := by
    filter_upwards [eventually_all.2 fun j => (hP j).2.2.2] with m hm x hx j using hm j x hx
  filter_upwards [w408410, w216720] with m hm1 w304552 x hx
  have w926297 := hm1 x hx
  have w513829 : w141201 π A P m x ≠ 0 := by
    rw [v288449.w852085 π A P m x (fun j => (w926297 j).1.differentiableAt) (fun j => (w926297 j).2)]
    exact Finset.prod_ne_zero_iff.2 fun j _ => (w304552 x hx j).2
  exact ⟨w513829, v288449.w368651 π A P hs m x (fun j => (w926297 j).1) (fun j => (w304552 x hx j).1) w513829⟩

namespace v288449

noncomputable section

def w308508 {ℓ : ℕ} (π : w478944 ℓ) (n : ℕ) (μ : ℕ → Fin n → ℂ) (hμ : Tendsto μ w947202 (𝓝 0)) :
    w478944 ℓ where
  r := π.r + n
  p := π.p
  lam m := Fin.append (π.lam m) (μ m)
  c := π.c
  κ := π.κ
  w427085 := π.w427085
  w378891 := by
    refine tendsto_pi_nhds.2 fun q => ?_
    induction q using Fin.addCases with
    | left q => simpa using tendsto_pi_nhds.1 π.w378891 q
    | right q => simpa using tendsto_pi_nhds.1 hμ q

def w088938 {N ℓ s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (i : w953077 N s ℓ) (b : Option (Fin s)) :
    X N ℓ :=
  b.elim (w838461 A s i) fun k => w059238 A k

def w194673 {N ℓ s : ℕ} (π : w478944 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (i : w953077 N s ℓ) (w873201 : Option (Fin s) → ℂ)
    (w : (Fin (π.r + (s + 1)) → ℂ) × (Fin π.p → ℂ) × (Fin N → ℂ)) : ℂ :=
  (Matrix.of fun a b : Option (Fin s) =>
    a.elim (w.1 (Fin.natAdd π.r ((finSuccEquiv s).symm b)) + w873201 b) fun j =>
      w596062 π (P j) (w088938 A i b) ((fun q => w.1 (Fin.castAdd (s + 1) q)), w.2.1, w.2.2)).det

theorem w620861 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : Type}
    [Fintype n] [DecidableEq n] (M : E → Matrix n n ℂ) (w579066 : E)
    (hM : ∀ a b, AnalyticAt ℂ (fun w => M w a b) w579066) :
    AnalyticAt ℂ (fun w => (M w).det) w579066 := by
  simp only [Matrix.det_apply]
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun a _ => hM _ _)

theorem w054891 {N ℓ s : ℕ} (π : w478944 ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (i : w953077 N s ℓ) (w873201 : Option (Fin s) → ℂ)
    (hP : ∀ j, AnalyticAt ℂ (P j) 0) : AnalyticAt ℂ (w194673 π A P i w873201) 0 := by
  classical
  have w424751 : AnalyticAt ℂ (fun w : (Fin (π.r + (s + 1)) → ℂ) × (Fin π.p → ℂ) × (Fin N → ℂ) =>
      (((fun q => w.1 (Fin.castAdd (s + 1) q)), w.2.1, w.2.2) : π.W N)) 0 := by
    refine (AnalyticAt.pi fun q => ?_).prod (AnalyticAt.prod ?_ ?_)
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (π.r + (s + 1)) => ℂ)
        (Fin.castAdd (s + 1) q)).comp (ContinuousLinearMap.fst ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0
    · exact ((ContinuousLinearMap.fst ℂ (Fin π.p → ℂ) (Fin N → ℂ)).comp
        (ContinuousLinearMap.snd ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0
    · exact ((ContinuousLinearMap.snd ℂ (Fin π.p → ℂ) (Fin N → ℂ)).comp
        (ContinuousLinearMap.snd ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0
  unfold w194673
  refine w620861 _ 0 fun a b => ?_
  cases a with
  | none =>
    simp only [Matrix.of_apply, Option.elim_none]
    exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (π.r + (s + 1)) => ℂ)
      (Fin.natAdd π.r ((finSuccEquiv s).symm b))).comp
        (ContinuousLinearMap.fst ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0).add analyticAt_const
  | some j =>
    simp only [Matrix.of_apply, Option.elim_some]
    exact AnalyticAt.comp_of_eq (w054465 π (P j) (w088938 A i b) (hP j)) w424751 rfl

theorem w155462 {ι : Type} [Fintype ι] (ρ : ℕ → ι → ℂ) (hρ : ∀ m, ‖ρ m‖ ≤ 1) :
    ∃ w873201, Tendsto ρ w947202 (𝓝 w873201) := by
  obtain ⟨w873201, -, h⟩ := (isCompact_closedBall (0 : ι → ℂ) 1).ultrafilter_le_nhds
    (Ultrafilter.map ρ (Filter.hyperfilter ℕ)) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff]
      exact Filter.mem_map.2 (Filter.univ_mem' fun m => by simpa using hρ m))
  refine ⟨w873201, ?_⟩
  rw [Ultrafilter.coe_map] at h
  exact h

end

end v288449

theorem w218513 : w013628 := by
  intro N ℓ s T hT S π A P hB w600426 h i
  classical
  obtain ⟨hs, w223311, hP⟩ := w600426
  obtain ⟨γ, w528902, ρ, hρ, w833284⟩ : ∃ γ : ℕ → ℂ, (∀ m, γ m ≠ 0) ∧ ∃ ρ : ℕ → Option (Fin s) → ℂ,
      (∀ m b, h m (v288449.w088938 A i b) = γ m * ρ m b) ∧ ∀ m, ‖ρ m‖ ≤ 1 := by
    let a : ℕ → Option (Fin s) → ℂ := fun m b => h m (v288449.w088938 A i b)
    have w713276 : ∀ m, (if a m = 0 then 1 else ((‖a m‖ : ℝ) : ℂ)) ≠ 0 := by
      intro m
      split_ifs with hz
      · exact one_ne_zero
      · exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    refine ⟨fun m => if a m = 0 then 1 else ((‖a m‖ : ℝ) : ℂ), w713276,
      fun m => (if a m = 0 then 1 else ((‖a m‖ : ℝ) : ℂ))⁻¹ • a m, fun m b => ?_, fun m => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_inv_cancel_left₀ (w713276 m)]
    · by_cases hz : a m = 0
      · simp [hz]
      · show ‖(if a m = 0 then (1 : ℂ) else ((‖a m‖ : ℝ) : ℂ))⁻¹ • a m‖ ≤ 1
        rw [if_neg hz, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  obtain ⟨w873201, w610867⟩ := v288449.w155462 ρ w833284
  let μ : ℕ → Fin (s + 1) → ℂ := fun m q => ρ m (finSuccEquiv s q) - w873201 (finSuccEquiv s q)
  have hμ : Tendsto μ w947202 (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun q => ?_
    have := (tendsto_pi_nhds.1 w610867 (finSuccEquiv s q)).sub_const (w873201 (finSuccEquiv s q))
    simpa using this
  let w358770 := v288449.w308508 π (s + 1) μ hμ
  refine ⟨w358770, v288449.w194673 π A P i w873201, w223311,
    v288449.w054891 π A P i w873201 (fun j => (hP j).1), γ, w528902, ?_⟩
  have hU : {w : π.W N | ∀ j, AnalyticAt ℂ (P j) w} ∈ 𝓝 (0 : π.W N) :=
    eventually_all.2 fun j => (hP j).1.eventually_analyticAt
  filter_upwards [v288449.w041584 T hT S π hB w223311 hU] with m hm x hx
  have hy : ∀ᶠ y in 𝓝 x, ∀ j, AnalyticAt ℂ (P j) (π.arg m y) :=
    (v288449.w805617 π m x).continuousAt.tendsto.eventually
      (eventually_all.2 fun j => (hm x hx j).eventually_analyticAt)
  filter_upwards [hy] with y hy'
  let w629218 : Matrix (Option (Fin s)) (Option (Fin s)) ℂ := Matrix.of fun a b =>
    a.elim (ρ m b) fun j => v288449.w596062 π (P j) (v288449.w088938 A i b) (π.arg m y)
  have hΦ : v288449.w194673 π A P i w873201 (w358770.arg m y) = w629218.det := by
    rw [show w358770.arg m y = (Fin.append (π.lam m) (μ m), π.v885041 m y.2, y.1) from rfl]
    unfold v288449.w194673
    congr 1
    ext a b
    cases a with
    | none => simp [w629218, μ]
    | some j => simp [w629218, w478944.arg]
  have hD : w979870 π A P (h m) m i y = (w629218.updateRow none (γ m • w629218 none)).det := by
    unfold w979870
    congr 1
    ext a b
    cases a with
    | none =>
      simp only [Matrix.of_apply, Option.elim_none, Matrix.updateRow_self, Pi.smul_apply,
        smul_eq_mul, w629218]
      exact hρ m b
    | some j =>
      rw [Matrix.updateRow_ne (by simp)]
      simp only [Matrix.of_apply, Option.elim_some, w629218]
      exact v288449.w821105 π m (P j) y (v288449.w088938 A i b) (hy' j).differentiableAt
  rw [hD, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, hΦ]

end w211692.F
