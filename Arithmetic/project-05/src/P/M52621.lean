import P.M79863

section

open w403962.v724242
namespace w595962

open Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g →
    ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

def v610481 (Ω : Matrix (Fin g) (Fin g) ℂ) : AddSubgroup (Fin g → ℂ) :=
  ((fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ)).mulVecLin.toAddMonoidHom.comp
    ((Int.castAddHom ℂ).compLeft _)).range

def w489685 (Λ Λ' : AddSubgroup (Fin g → ℂ)) : Prop :=
  ∃ T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), ∀ v, T v ∈ Λ' ↔ v ∈ Λ

structure w100347 (f : (Fin g → ℂ) → ι → ℂ) (Λ : AddSubgroup (Fin g → ℂ)) : Prop where
  differentiable : Differentiable ℂ f
  ne_zero : ∀ z, f z ≠ 0
  w808836 : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  fibre : ∀ z w, (∃ c : ℂ, f z = c • f w) ↔ z - w ∈ Λ
  compact : ∃ K, IsCompact K ∧ ∀ z, ∃ w ∈ K, z - w ∈ Λ

end w595962

end

section

open w403962.w730371
namespace w595962

open Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g →
    ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem w028205 [DecidableEq ι] (x : ι → ℂ) (P : MvPolynomial ι ℂ) :
    HasStrictFDerivAt (fun y : ι → ℂ => eval y P)
      (∑ j, eval x (pderiv j P) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j) x := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hasStrictFDerivAt_const c x
  | add p q hp hq => simpa [add_smul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p v hp =>
    simp only [map_mul, eval_X]
    convert hp.fun_mul (hasStrictFDerivAt_apply (𝕜 := ℂ) v x) using 1
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X, add_smul,
      Finset.sum_add_distrib,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_eq_single v (fun u _ hu => by simp [hu.symm]) (by simp)]
    simp

private theorem w196662 [DecidableEq ι] {κ : Type} [Fintype κ] (e : κ → ι) {Q : ι →
    MvPolynomial ι ℂ} {x : ι → ℂ}
    (hQ : ∀ b ∉ Set.range e, (∀ i ∈ (Q b).vars, i = b ∨ i ∈ Set.range e) ∧
      eval x (pderiv b (Q b)) ≠ 0) :
    ∃ D : (ι → ℂ) ≃L[ℂ] (ι → ℂ), (∀ v k, D v (e k) = v (e k)) ∧
      HasStrictFDerivAt (fun (y : ι → ℂ) i => if i ∈ Set.range e then y i else eval y (Q i))
        (D : (ι → ℂ) →L[ℂ] (ι → ℂ)) x := by
  let D : (ι → ℂ) →L[ℂ] (ι → ℂ) := ContinuousLinearMap.pi fun i =>
    if i ∈ Set.range e then ContinuousLinearMap.proj i else ∑ j,
      eval x (pderiv j (Q i)) • ContinuousLinearMap.proj j
  have h1 : ∀ v, ∀ i ∈ Set.range e, D v i = v i := fun v i hi => by
    simp only [D, ContinuousLinearMap.pi_apply, ite_eq_left hi, ContinuousLinearMap.proj_apply]
  have h2 : Function.Injective D := (injective_iff_map_eq_zero D).2 fun v w573381 => by
    have h3 : ∀ i ∈ Set.range e, v i = 0 := fun i hi => by rw [← h1 v i hi, w573381]; rfl
    funext b
    by_cases hb : b ∈ Set.range e
    · exact h3 b hb
    have h4 := congrFun w573381 b
    simp only [D, ContinuousLinearMap.pi_apply, ite_eq_right hb, _root_.sum_apply,
      _root_.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.zero_apply] at h4
    rw [Finset.sum_eq_single b (fun j _ hj => ?_) (by simp)] at h4
    · exact (mul_eq_zero.1 h4).resolve_left (hQ b hb).2
    · by_cases w573381 : j ∈ (Q b).vars
      · rw [h3 j (((hQ b hb).1 j w573381).resolve_left hj), mul_zero]
      · rw [pderiv_eq_zero_of_notMem_vars w573381, map_zero, zero_mul]
  refine ⟨(LinearEquiv.ofInjectiveEndo (D : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) h2).toContinuousLinearEquiv,
    fun v k => h1 v _ ⟨k, rfl⟩, ?_⟩
  change HasStrictFDerivAt _ D x
  refine hasStrictFDerivAt_pi.2 fun i => ?_
  split_ifs
  exacts [hasStrictFDerivAt_apply i x, w028205 x _]

theorem w100347.w732709 [DecidableEq ι] (h : w100347 f Λ) (h' : w100347 f' Λ')
    {e : Option (Fin g) → ι}
    (w413410 : Function.Injective e) {d : ℕ} {Q : ι → MvPolynomial ι ℂ} {w w' : Fin g →
      ℂ} {c : ℂ} (hw : f w = c • f' w')
    (hQ : ∀ b ∉ Set.range e, (Q b).IsHomogeneous d ∧ (∀ i ∈ (Q b).vars, i = b ∨ i ∈ Set.range e) ∧
      (∀ z, eval (f z) (Q b) = 0) ∧ (∀ z, eval (f' z) (Q b) = 0) ∧
        eval (f w) (pderiv b (Q b)) ≠ 0) :
    ∀ᶠ z in 𝓝 w, ∃ z', ∃ a : ℂ, f z = a • f' z' := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact h.ne_zero w (by simpa using hw)
  obtain ⟨D, hD, hΦ⟩ :=
    w196662 e (Q := Q) (x := f w) fun b hb => ⟨(hQ b hb).2.1, (hQ b hb).2.2.2.2⟩
  set Φ : (ι → ℂ) → ι → ℂ := fun y i => if i ∈ Set.range e then y i else eval y (Q i) with w469143
  let G : ℂ × (Fin g → ℂ) → ι → ℂ := fun p => p.1 • f' p.2
  have hf' : HasStrictFDerivAt f' (fderiv ℂ f' w') w' :=
    (w261537 isOpen_univ h'.differentiable.differentiableOn w'
      trivial).hasStrictFDerivAt
  let G' : ℂ × (Fin g → ℂ) →L[ℂ] (ι → ℂ) :=
    c • (fderiv ℂ f' w').comp (.snd ℂ _ _) + (ContinuousLinearMap.fst ℂ ℂ (Fin g → ℂ)).smulRight
      (f' w')
  have hG : HasStrictFDerivAt G G' (c, w') :=
    (hasStrictFDerivAt_fst (𝕜 := ℂ) (p := (c, w'))).fun_smul
      (hf'.comp (c, w') (hasStrictFDerivAt_snd (𝕜 := ℂ) (p := (c, w'))))
  have w736210 : G (c, w') = f w := hw.symm
  have w917020 : ∀ p, ∀ b ∉ Set.range e, Φ (G p) b = 0 := fun p b hb => by
    simp only [w469143, ite_eq_right hb, G]
    rw [w310208 (hQ b hb).1, (hQ b hb).2.2.2.1, mul_zero]
  have w536993 : ∀ v, ∀ b ∉ Set.range e, D (G' v) b = 0 := fun v b hb => by
    have h1 := (hasStrictFDerivAt_pi'.1 ((w736210 ▸ hΦ).comp (c, w') hG) b).hasFDerivAt
    simp only [w917020 _ b hb] at h1
    exact congrArg (· v) (h1.unique (hasFDerivAt_const _ _))
  let π : (ι → ℂ) →L[ℂ] (Option (Fin g) → ℂ) := .pi fun k => .proj (e k)
  have hinj : Function.Injective (π.comp G') := (injective_iff_map_eq_zero _).2 fun v w573381 => by
    have h1 : G' v = 0 := D.map_eq_zero_iff.1 <| funext fun b => by
      by_cases hb : b ∈ Set.range e
      · obtain ⟨k, rfl⟩ := hb
        exact (hD _ k).trans (congrFun w573381 k)
      · exact w536993 v b hb
    replace h1 : c • fderiv ℂ f' w' v.2 + v.1 • f' w' = 0 := h1
    have h2 : v.2 = 0 := h'.w808836 w' v.2 (-(c⁻¹ * v.1)) <| by
      rw [← inv_smul_smul₀ hc (fderiv ℂ f' w' v.2), eq_neg_of_add_eq_zero_left h1, smul_neg,
        smul_smul, neg_smul]
    rw [h2, map_zero, smul_zero, zero_add] at h1
    exact Prod.ext ((smul_eq_zero.1 h1).resolve_right (h'.ne_zero w')) h2
  have w428092 := (π.hasStrictFDerivAt.comp (c, w') hG).map_nhds_eq_of_surj <| LinearMap.range_eq_top.2
    <|
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [add_comm])).1 hinj
  have hL := hΦ.eventually_left_inverse
  have hcont : Tendsto f (𝓝 w) (𝓝 (f w)) := h.differentiable.continuous.continuousAt
  have w112793 : Tendsto G (𝓝 (c, w')) (𝓝 (f w)) := w736210 ▸ hG.continuousAt.tendsto
  have h1 := image_mem_map (m := fun p => π (G p)) (w112793.eventually hL)
  rw [w428092, w736210] at h1
  filter_upwards [hcont.eventually hL, (π.continuous.continuousAt.tendsto.comp hcont) h1] with z hz
    ⟨p, hp, hpz⟩
  refine ⟨p.2, p.1, ?_⟩
  rw [← hz]
  refine (congrArg _ (funext fun b => ?_)).trans hp
  by_cases hb : b ∈ Set.range e
  · obtain ⟨k, rfl⟩ := hb
    simp only [w469143, ite_eq_left (Set.mem_range_self k)]
    exact (congrFun hpz k).symm
  · rw [w917020 p b hb]
    simp only [w469143, ite_eq_right hb, (hQ b hb).2.2.1]

end w595962

end
