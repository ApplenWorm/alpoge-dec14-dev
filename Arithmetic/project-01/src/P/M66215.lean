import P.M53587

set_option autoImplicit false

noncomputable section
namespace w810138.v818778
open Filter Topology MvPolynomial

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]

structure w889322 (φ : E → ι → ℂ) : Prop where
  smooth : ContDiff ℂ 1 φ
  w729444 : ∀ (z : E) (s : ℂ) (v : E), s • φ z + fderiv ℂ φ z v = 0 → s = 0 ∧ v = 0
  w153357 : ∀ (w : E) (a b : ι), ∃ Q, w232148 8 Q ∧ ∀ z, φ ((2 : ℂ) • z - w) a * φ ((2 : ℂ) • z + w) b = Q (φ z)

def v527894 {T : Type} (φ : E → ι → ℂ) (p : T → E) (K : ℕ) : Prop :=
  ∀ k ≤ K, ∀ G, w232148 k G → (∀ a, G (φ (p a)) = 0) → ∀ z, G (φ z) = 0

def v439092 (φ : E → ι → ℂ) (q : ℂ × E) : ι → ℂ := q.1 • φ q.2

omit [FiniteDimensional ℂ E] in
theorem w889322.v559849 {φ : E → ι → ℂ} (h : w889322 φ) (z : E) : ∃ a, φ z a ≠ 0 := by
  by_contra hc
  push Not at hc
  have : φ z = 0 := funext hc
  exact one_ne_zero (h.w729444 z 1 0 (by simp [this])).1

omit [FiniteDimensional ℂ E] in
theorem w889322.v029875 {φ : E → ι → ℂ} (h : w889322 φ) : Differentiable ℂ φ := h.smooth.differentiable one_ne_zero

omit [FiniteDimensional ℂ E] in
theorem w889322.w116995 {φ : E → ι → ℂ} (h : w889322 φ) (q : ℂ × E) (hq : q.1 ≠ 0) :
    ∃ D : (ℂ × E) →L[ℂ] ι → ℂ, HasStrictFDerivAt (v439092 φ) D q ∧ Function.Injective D := by
  have h1 : HasStrictFDerivAt φ (fderiv ℂ φ q.2) q.2 := h.smooth.contDiffAt.hasStrictFDerivAt one_ne_zero
  have h2 := h1.comp q (hasStrictFDerivAt_snd (𝕜 := ℂ) (p := q))
  have h3 := (hasStrictFDerivAt_fst (𝕜 := ℂ) (p := q)).smul h2
  refine ⟨_, h3, (injective_iff_map_eq_zero _).2 fun v w573381 => ?_⟩
  have hv' : v.1 • φ q.2 + fderiv ℂ φ q.2 (q.1 • v.2) = 0 := by
    rw [map_smul, add_comm]
    simpa using w573381
  obtain ⟨e1, e2⟩ := h.w729444 _ _ _ hv'
  exact Prod.ext e1 ((smul_eq_zero.1 e2).resolve_left hq)

theorem w812103 {x y : ι → ℂ} {a : ι} (ha : y a ≠ 0) (h : ∀ b, y a * x b = y b * x a) :
    x = (x a / y a) • y := by
  ext b
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination h b

theorem w391324 {κ T : Type} [Fintype κ] {φ φ' : E → ι → ℂ} (h : w889322 φ) (h' : w889322 φ') {p p' : T → E}
    {k K : ℕ} (hdim : Module.finrank ℂ (ℂ × E) = Module.finrank ℂ (κ → ℂ))
    (hrel : ∀ W : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ, ∃ F : MvPolynomial (Option κ) ℂ, F ≠ 0 ∧ F.IsHomogeneous k ∧
      ∀ z, eval (W (φ z)) F = 0)
    (hk : k ≤ K) (hK : Fintype.card ι * k ≤ K) (hd : v527894 φ p K) (hd' : v527894 φ' p' K)
    (w484628 : ∀ a, ∃ s : ℂ, s ≠ 0 ∧ φ (p a) = s • φ' (p' a)) :
    ∃ (a : T) (s : ℂ) (ψ : E → ℂ × E), s ≠ 0 ∧ ψ (p a) = (s, p' a) ∧ DifferentiableAt ℂ ψ (p a) ∧
      ∀ᶠ z in 𝓝 (p a), v439092 φ' (ψ z) = φ z := by
  classical
  obtain ⟨D₁, w731726, hi₁⟩ := h.w116995 (1, 0) one_ne_zero
  obtain ⟨L, hL⟩ := w681988 hi₁
  let e : (ℂ × E) ≃L[ℂ] κ → ℂ := ContinuousLinearEquiv.ofFinrankEq hdim
  let t : (ι → ℂ) →L[ℂ] κ → ℂ := (e : (ℂ × E) →L[ℂ] κ → ℂ).comp L
  let W : ι → (ι → ℂ) →L[ℂ] Option κ → ℂ := fun i =>
    ContinuousLinearMap.pi fun o => o.elim (ContinuousLinearMap.proj i) fun j =>
      (ContinuousLinearMap.proj j).comp t
  have w041106 : ∀ i x, W i x none = x i := fun _ _ => rfl
  have hWs : ∀ i x j, W i x (some j) = t x j := fun _ _ _ => rfl
  obtain ⟨r₁, hr₁, -, -⟩ := v403238 (t.hasStrictFDerivAt.comp (1, 0) w731726)
    (fun u v huv => by
      have : e (L (D₁ u)) = e (L (D₁ v)) := huv
      rw [hL, hL] at this
      exact e.injective this) hdim
  have w159613 : ∀ i, ∃ (l : ℕ) (Q : MvPolynomial (Option κ) ℂ), l ≤ k ∧ Q.IsHomogeneous l ∧
      (∀ z, eval (W i (φ z)) Q = 0) ∧ ∃ z, eval (W i (φ z)) (pderiv none Q) ≠ 0 := by
    intro i
    obtain ⟨F, hF0, hF, w599514⟩ := hrel (W i)
    refine w513663 (fun z => W i (φ z)) (fun l P hP h0 w573381 => ?_) k F hF0 hF w599514
    refine w969277 h0 (hr₁.mono fun u hu => ⟨W i (v439092 φ (r₁ u)), hu, ?_⟩)
    rw [v439092, map_smul, w523647 hP, w573381, mul_zero]
  choose l Q hl hQ w715335 w398051 using w159613
  have w365541 : w232148 (∑ i, (l i - 1)) fun x => ∏ i, eval (W i x) (pderiv none (Q i)) :=
    w232148.v227210 Finset.univ fun i => w254252 (hQ i).pderiv (W i : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ)
  have hsum : ∑ i, (l i - 1) ≤ K := by
    refine le_trans ?_ hK
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => l i - 1) k fun i _ => (Nat.sub_le _ _).trans (hl i)
    simpa using this
  obtain ⟨z₁, hz₁⟩ := w491489 Finset.univ (fun i z => eval (W i (φ z)) (pderiv none (Q i)))
    (fun i => by
      have := (w247572 (pderiv none (Q i))).comp ((W i).differentiable.comp h.v029875)
      exact this) w398051
  obtain ⟨a, ha⟩ : ∃ a, ∏ i, eval (W i (φ (p a))) (pderiv none (Q i)) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hz₁ (hd _ hsum _ w365541 hc z₁)
  have ha' : ∀ i, eval (W i (φ (p a))) (pderiv none (Q i)) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.1 ha i (Finset.mem_univ i)
  have w267759 : ∀ i (q : ℂ × E), eval (W i (v439092 φ' q)) (Q i) = 0 := by
    intro i q
    have hf := w254252 (hQ i) (W i : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ)
    have := hd' _ ((hl i).trans hk) _ hf (fun c => by
      obtain ⟨s, hs, w410163⟩ := w484628 c
      have h1 := w715335 i (p c)
      rw [w410163, map_smul, w523647 (hQ i)] at h1
      exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hs)) q.2
    rw [v439092, map_smul, w523647 (hQ i)]
    exact mul_eq_zero_of_right _ this
  obtain ⟨s, hs, w410163⟩ := w484628 a
  have hx : v439092 φ' (s, p' a) = φ (p a) := w410163.symm
  have hG : ∀ i, HasStrictFDerivAt (fun x => eval (W i x) (Q i))
      ((w339150 (Q i) (W i (φ (p a)))).comp (W i)) (φ (p a)) := fun i =>
    (w018071 (Q i) _).comp _ (W i).hasStrictFDerivAt
  have w441061 : ∀ v, t v = 0 → (∀ i, w339150 (Q i) (W i (φ (p a))) (W i v) = 0) → v = 0 := by
    intro v w573381 hq
    ext i
    have := hq i
    rw [w538036, Fintype.sum_option] at this
    simp only [hWs, w573381, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, w041106] at this
    exact (mul_eq_zero.1 this).resolve_left (ha' i)
  have hΨ := (t.hasStrictFDerivAt (x := φ (p a))).prodMk (hasStrictFDerivAt_pi.2 hG)
  obtain ⟨U, hU, hinj⟩ := w433895 hΨ ((injective_iff_map_eq_zero _).2 fun v w573381 =>
    w441061 v (congrArg Prod.fst w573381) fun i => congrFun (congrArg Prod.snd w573381) i)
  obtain ⟨D', hD', hi'⟩ := h'.w116995 (s, p' a) hs
  have w376249 : Function.Injective (t.comp D') := by
    refine (injective_iff_map_eq_zero _).2 fun v w573381 => ?_
    refine (injective_iff_map_eq_zero _).1 hi' v (w441061 _ w573381 fun i => ?_)
    have h1 : HasFDerivAt (fun x => eval (W i x) (Q i)) ((w339150 (Q i) (W i (φ (p a)))).comp (W i))
        (v439092 φ' (s, p' a)) := by rw [hx]; exact (hG i).hasFDerivAt
    have h2 := h1.comp (s, p' a) hD'.hasFDerivAt
    have h3 : ((fun x => eval (W i x) (Q i)) ∘ v439092 φ') = fun _ => 0 := by
      funext q
      rw [Function.comp_apply]
      exact w267759 i q
    rw [h3] at h2
    exact (ContinuousLinearMap.ext_iff.1 (h2.unique (hasFDerivAt_const (0 : ℂ) _)) v)
  obtain ⟨r, hr, hr0, hrd⟩ := v403238 (t.hasStrictFDerivAt.comp (s, p' a) hD') w376249 hdim
  simp only [hx] at hr hr0 hrd
  have w362656 : DifferentiableAt ℂ (fun z => t (φ z)) (p a) := t.differentiableAt.comp _ (h.v029875 _)
  have hψ : DifferentiableAt ℂ (fun z => r (t (φ z))) (p a) := hrd.comp (p a) w362656
  refine ⟨a, s, fun z => r (t (φ z)), hs, hr0, hψ, ?_⟩
  have e1 : ∀ᶠ z in 𝓝 (p a), φ z ∈ U := (h.v029875 _).continuousAt.eventually hU
  have e2 : ∀ᶠ z in 𝓝 (p a), v439092 φ' (r (t (φ z))) ∈ U := by
    have c1 : Tendsto (fun z => r (t (φ z))) (𝓝 (p a)) (𝓝 (s, p' a)) := hr0 ▸ hψ.continuousAt
    have c2 : Tendsto (v439092 φ') (𝓝 (s, p' a)) (𝓝 (φ (p a))) := hx ▸ hD'.continuousAt
    exact (c2.comp c1).eventually hU
  filter_upwards [e1, e2, w362656.continuousAt.eventually hr] with z h1 h2 h3
  refine hinj h2 h1 (Prod.ext h3 (funext fun i => ?_))
  exact (w267759 i _).trans (w715335 i z).symm

theorem w350738 {κ T : Type} [Fintype κ] [AddCommGroup T] {φ φ' : E → ι → ℂ} (h : w889322 φ) (h' : w889322 φ')
    (p p' : T →+ E) {k K : ℕ} (hdim : Module.finrank ℂ (ℂ × E) = Module.finrank ℂ (κ → ℂ))
    (hrel : ∀ W : (ι → ℂ) →ₗ[ℂ] Option κ → ℂ, ∃ F : MvPolynomial (Option κ) ℂ, F ≠ 0 ∧ F.IsHomogeneous k ∧
      ∀ z, eval (W (φ z)) F = 0)
    (hk : k ≤ K) (hK : Fintype.card ι * k ≤ K) (w306891 : 16 ≤ K) (hd : v527894 φ p K) (hd' : v527894 φ' p' K)
    (w484628 : ∀ a, ∃ s : ℂ, s ≠ 0 ∧ φ (p a) = s • φ' (p' a)) :
    ∃ (R : E →L[ℂ] E) (b : E), ∀ z, ∃ s : ℂ, s ≠ 0 ∧ φ' (R z + b) = s • φ z := by
  obtain ⟨a, s, ψ, hs, w774950, w572745, hψ⟩ := w391324 h h' hdim hrel hk hK hd hd' w484628
  obtain ⟨b₀, hb₀⟩ := h.v559849 ((2 : ℂ) • p a + p a)
  obtain ⟨b₁, hb₁⟩ := h'.v559849 ((2 : ℂ) • p' a + p' a)
  obtain ⟨a₁, ha₁⟩ := h'.v559849 (p' a)
  choose Q hQ w137746 using fun i => h.w153357 (p a) i b₀
  choose Q' hQ' w243618 using fun i => h'.w153357 (p' a) i b₁
  have hG : ∀ i j z, Q' i (φ' z) * Q j (φ' z) - Q' j (φ' z) * Q i (φ' z) = 0 := by
    intro i j
    refine hd' 16 w306891 _ (((hQ' i).mul (hQ j)).v121055 ((hQ' j).mul (hQ i))) fun c => ?_
    obtain ⟨u, hu, w012213⟩ := w484628 c
    obtain ⟨r, -, w485201⟩ := w484628 (c + c - a)
    rw [map_sub, map_add, map_sub, map_add, ← two_smul ℂ, ← two_smul ℂ] at w485201
    have hi := w137746 i (p c)
    have hj := w137746 j (p c)
    rw [w012213, (hQ i).w711540, w485201] at hi
    rw [w012213, (hQ j).w711540, w485201] at hj
    simp only [Pi.smul_apply, smul_eq_mul] at hi hj
    refine mul_left_cancel₀ (pow_ne_zero 8 hu) ?_
    show u ^ 8 * (Q' i (φ' (p' c)) * Q j (φ' (p' c)) - Q' j (φ' (p' c)) * Q i (φ' (p' c))) = _
    rw [← w243618 i, ← w243618 j]
    linear_combination
      (φ' ((2 : ℂ) • p' c - p' a) j * φ' ((2 : ℂ) • p' c + p' a) b₁) * hi -
        (φ' ((2 : ℂ) • p' c - p' a) i * φ' ((2 : ℂ) • p' c + p' a) b₁) * hj
  have hc := h.v029875.continuous
  have hc' := h'.v029875.continuous
  have hx : s • φ' (p' a) = φ (p a) := by
    have := hψ.self_of_nhds
    rwa [w774950] at this
  have t0 : Tendsto ψ (𝓝 (p a)) (𝓝 (s, p' a)) := w774950 ▸ w572745.continuousAt
  have t1 : Tendsto (fun z => (ψ z).2) (𝓝 (p a)) (𝓝 (p' a)) := (continuous_snd.tendsto _).comp t0
  have w263080 : ∀ w : E, (2 : ℂ) • w - w = w := fun w => by rw [two_smul, add_sub_cancel_right]
  have t2 : Tendsto (fun z => (2 : ℂ) • z - p a) (𝓝 (p a)) (𝓝 (p a)) := by
    have : Continuous fun z : E => (2 : ℂ) • z - p a := by fun_prop
    simpa only [w263080] using this.tendsto (p a)
  have w823203 : Tendsto (fun z => (2 : ℂ) • (ψ z).2 - p' a) (𝓝 (p a)) (𝓝 (p' a)) := by
    simpa only [w263080] using (t1.const_smul (2 : ℂ)).sub_const (p' a)
  have w748634 : Tendsto (fun z => φ' ((2 : ℂ) • (ψ z).2 - p' a) a₁) (𝓝 (p a)) (𝓝 (φ' (p' a) a₁)) :=
    (((continuous_apply a₁).comp hc').tendsto _).comp w823203
  have w874698 : Tendsto (fun z => φ ((2 : ℂ) • z - p a) a₁ / φ' ((2 : ℂ) • (ψ z).2 - p' a) a₁) (𝓝 (p a)) (𝓝 s) := by
    have := ((((continuous_apply a₁).comp hc).tendsto _).comp t2).div w748634 ha₁
    convert this using 2
    · rfl
    · simp only [Function.comp, ← hx, Pi.smul_apply, smul_eq_mul]
      field_simp
  have n0 : ∀ᶠ z in 𝓝 (p a), φ ((2 : ℂ) • z + p a) b₀ ≠ 0 := by
    have : Continuous fun z : E => φ ((2 : ℂ) • z + p a) b₀ := by fun_prop
    exact this.continuousAt.eventually_ne hb₀
  have n1 : ∀ᶠ z in 𝓝 (p a), φ' ((2 : ℂ) • (ψ z).2 + p' a) b₁ ≠ 0 := by
    have : Continuous fun z : E => φ' ((2 : ℂ) • z + p' a) b₁ := by fun_prop
    exact t1.eventually (this.continuousAt.eventually_ne hb₁)
  obtain ⟨D', hD', hi'⟩ := h'.w116995 (s, p' a) hs
  obtain ⟨U, hU, hinj⟩ := w433895 hD' hi'
  have w065700 : ∀ᶠ z in 𝓝 (p a), (ψ ((2 : ℂ) • z - p a)).2 = (2 : ℂ) • (ψ z).2 - p' a := by
    filter_upwards [hψ, t2.eventually hψ, n0, n1, w748634.eventually_ne ha₁, (t0.comp t2).eventually hU,
      (w874698.prodMk_nhds w823203).eventually hU] with z e1 e2 m0 m1 w066881 u1 w780697
    refine congrArg Prod.snd (hinj u1 w780697 (e2.trans (w812103 w066881 fun j => ?_)))
    have g := hG a₁ j (ψ z).2
    rw [← w243618 a₁, ← w243618 j] at g
    have hi := w137746 a₁ z
    have hj := w137746 j z
    rw [← e1, v439092, (hQ _).w711540] at hi hj
    refine mul_left_cancel₀ (mul_ne_zero m0 m1) ?_
    linear_combination (ψ z).1 ^ 8 * g +
      (φ' ((2 : ℂ) • (ψ z).2 - p' a) a₁ * φ' ((2 : ℂ) • (ψ z).2 + p' a) b₁) * hj -
      (φ' ((2 : ℂ) • (ψ z).2 - p' a) j * φ' ((2 : ℂ) • (ψ z).2 + p' a) b₁) * hi
  have tr : Tendsto (fun u : E => p a + u) (𝓝 0) (𝓝 (p a)) := by
    simpa using (continuous_const_add (p a)).tendsto (0 : E)
  have w579870 : DifferentiableAt ℂ (fun u : E => (ψ (p a + u)).2 - p' a) 0 := by
    have h1 : DifferentiableAt ℂ ψ (p a + 0) := by rwa [add_zero]
    exact ((h1.comp (0 : E) (differentiableAt_id.const_add (p a))).snd).sub_const _
  have w745081 := w677994 w579870.hasFDerivAt (by simp [w774950]) ((tr.eventually w065700).mono fun u hu => by
    have e : (2 : ℂ) • (p a + u) - p a = p a + (2 : ℂ) • u := by rw [smul_add, two_smul]; abel
    rw [e] at hu
    show (ψ (p a + (2 : ℂ) • u)).2 - p' a = (2 : ℂ) • ((ψ (p a + u)).2 - p' a)
    rw [hu, smul_sub, two_smul ℂ (p' a)]; abel)
  set R := fderiv ℂ (fun u : E => (ψ (p a + u)).2 - p' a) 0
  have w159613 : ∀ i j u, φ (p a + u) i * φ' (R u + p' a) j - φ (p a + u) j * φ' (R u + p' a) i = 0 := by
    intro i j
    have d1 := h.v029875
    have d2 := h'.v029875
    refine w169586 (a := 0) (by fun_prop) ?_
    filter_upwards [w745081, tr.eventually hψ] with u e1 e2
    rw [← e1, sub_add_cancel, ← e2, v439092]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨R, p' a - R (p a), fun z => ?_⟩
  obtain ⟨i, hi⟩ := h.v559849 z
  obtain ⟨j, hj⟩ := h'.v559849 (R z + (p' a - R (p a)))
  have w527694 : φ' (R z + (p' a - R (p a))) = (φ' (R z + (p' a - R (p a))) i / φ z i) • φ z := by
    refine w812103 hi fun c => ?_
    have := w159613 i c (z - p a)
    rw [add_sub_cancel, map_sub, show R z - R (p a) + p' a = R z + (p' a - R (p a)) by abel] at this
    exact sub_eq_zero.1 this
  refine ⟨_, fun h0 => hj ?_, w527694⟩
  rw [w527694, h0, zero_smul, Pi.zero_apply]

end w810138.v818778
