import P.M21129
set_option autoImplicit false

noncomputable section
open Filter Topology Matrix w341306 w341306.w776185
open scoped ContDiff ComplexOrder
namespace w675311.w776185.w358809
variable {n N : ℕ} {p₀ p p₀' p' : E n → E N} {φ φ' τ₀ τ : E n → E n} {s₀ s : E n → ℂ} {g : w427199 N} {y : E n}

theorem w342563 {x : E N} (h : x ≠ 0) : w530770 x x ≠ 0 := fun e => h (dotProduct_star_self_eq_zero.1 e)
theorem w486177 (a b : ℂ) (x z : E N) : w530770 (a • x) (b • z) = star a * b * w530770 x z := by
  rw [w530770, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc, w530770]
theorem w433793 (h : ContDiffAt ℝ ∞ p y) (h' : ContDiffAt ℝ ∞ p' y) : ContDiffAt ℝ ∞ (fun z => w530770 (p z) (p' z)) y :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => star (p z i) * p' z i) fun i _ =>
    (Complex.conjCLE.contDiff.contDiffAt.comp y (contDiffAt_pi.1 h i)).mul (contDiffAt_pi.1 h' i)
theorem w293067 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E n → F} (h : AnalyticAt ℂ f y) : HasFDerivAt f (fderiv ℝ f y) y :=
  (h.differentiableAt.restrictScalars ℝ).hasFDerivAt
def w723876 (g : w427199 N) (p₀ p : E n → E N) (φ : E n → E n) (y : E n) : ℂ := w530770 (g *ᵥ p₀ y) (p (φ y)) * (w530770 (p₀ y) (p₀ y))⁻¹
def W (g : w427199 N) (p₀ p : E n → E N) (φ : E n → E n) (y : E n) : E n →L[ℝ] ℂ :=
  ∑ j, w250974 p (φ y) j • (w833574 j ∘L fderiv ℝ φ y) - ∑ j, w250974 p₀ y j • w833574 j + -((w723876 g p₀ p φ y)⁻¹ • fderiv ℝ (w723876 g p₀ p φ) y)
theorem w385314 (h : w566318 p y) : p y ≠ 0 := fun o => one_ne_zero (h.2 1 0 (by simp [o])).1
theorem w778347 (a₀ : w566318 p₀ y) (a : AnalyticAt ℂ p (φ y)) (d : ContDiffAt ℝ ∞ φ y) : ContDiffAt ℝ ∞ (w723876 g p₀ p φ) y := by
  have c : ContDiffAt ℝ ∞ p₀ y := a₀.1.contDiffAt.restrict_scalars ℝ
  exact (w433793 (p := fun z => g *ᵥ p₀ z) (contDiffAt_pi.2 fun i => ContDiffAt.sum (s := Finset.univ) (f := fun j z => g i j * p₀ z j)
    fun j _ => contDiffAt_const.mul (contDiffAt_pi.1 c j))
    ((a.contDiffAt.restrict_scalars ℝ).comp y d)).mul ((w433793 c c).inv (w342563 (w385314 a₀)))
theorem w613781 (a : AnalyticAt ℂ p y) (v : E n) : ∑ j, w250974 p y j * v j = w530770 (p y) (fderiv ℝ p y v) / w530770 (p y) (p y) := by
  have e : fderiv ℝ p y v = ∑ j, v j • v078156 p y j := by
    rw [a.differentiableAt.fderiv_restrictScalars ℝ]
    refine (congrArg (fderiv ℂ p y) (pi_eq_sum_univ' v)).trans ?_
    simp only [map_sum, map_smul, v078156]
  rw [e, w530770, dotProduct_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_smul, smul_eq_mul, mul_div_assoc, mul_comm]
  rfl
theorem w573381 (a : w566318 p y) (a' : AnalyticAt ℂ p' (τ y)) (t : AnalyticAt ℂ τ y) (u : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) (v : E n) :
    ∑ j, w250974 p' (τ y) j * fderiv ℝ τ y v j = ∑ j, w250974 p y j * v j + fderiv ℝ s y v / s y := by
  have k : fderiv ℝ p' (τ y) (fderiv ℝ τ y v) = s y • fderiv ℝ p y v + fderiv ℝ s y v • p y := DFunLike.congr_fun
    (((w293067 a').comp y (w293067 t)).unique (((w293067 u).smul (w293067 a.1)).congr_of_eventuallyEq (e.mono fun _ o => o.2))) v
  obtain ⟨s0, w⟩ := e.self_of_nhds
  have := w342563 (w385314 a)
  have := star_ne_zero.2 s0
  rw [w613781 a', w613781 a.1, k, w, show ∀ x b c : E N, w530770 x (b + c) = w530770 x b + w530770 x c from fun _ _ _ => dotProduct_add _ _ _, w486177, w486177, w486177]
  field_simp
theorem w366804 (a₀ : w566318 p₀ y) (a : w566318 p (φ y)) (w519931 : w566318 p₀' (τ₀ y)) (a' : AnalyticAt ℂ p' (φ' (τ₀ y))) (t₀ : AnalyticAt ℂ τ₀ y)
    (t : AnalyticAt ℂ τ (φ y)) (u₀ : AnalyticAt ℂ s₀ y) (u : AnalyticAt ℂ s (φ y)) (d : ContDiffAt ℝ ∞ φ y) (d' : ContDiffAt ℝ ∞ φ' (τ₀ y))
    (e : ∀ᶠ z in 𝓝 y, φ' (τ₀ z) = τ (φ z)) (e₀ : ∀ᶠ z in 𝓝 y, s₀ z ≠ 0 ∧ p₀' (τ₀ z) = s₀ z • p₀ z)
    (e₁ : ∀ᶠ z in 𝓝 (φ y), s z ≠ 0 ∧ p' (τ z) = s z • p z) (r : w723876 g p₀ p φ y ≠ 0) :
    W g p₀' p' φ' (τ₀ y) ∘L fderiv ℝ τ₀ y = W g p₀ p φ y := by
  have w309973 : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E n → F} {z}, ContDiffAt ℝ ∞ f z → HasFDerivAt f (fderiv ℝ f z) z :=
    fun h => (h.differentiableAt (by simp)).hasFDerivAt
  have q : ∀ᶠ z in 𝓝 y, s₀ z * w723876 g p₀' p' φ' (τ₀ z) = s (φ z) * w723876 g p₀ p φ z := by
    filter_upwards [e, e₀, d.continuousAt.eventually e₁] with z b c f
    have := c.1
    have := star_ne_zero.2 c.1
    rw [w723876, w723876, b, c.2, f.2, mulVec_smul, w486177, w486177, mul_inv]
    generalize (w530770 (p₀ z) (p₀ z))⁻¹ = i
    field_simp
  refine ContinuousLinearMap.ext fun v => ?_
  have w456038 : fderiv ℝ φ' (τ₀ y) (fderiv ℝ τ₀ y v) = fderiv ℝ τ (φ y) (fderiv ℝ φ y v) :=
    DFunLike.congr_fun (((w309973 d').comp y (w293067 t₀)).unique (((w293067 t).comp y (w309973 d)).congr_of_eventuallyEq e)) v
  have w475049 : s₀ y * fderiv ℝ (w723876 g p₀' p' φ') (τ₀ y) (fderiv ℝ τ₀ y v) + w723876 g p₀' p' φ' (τ₀ y) * fderiv ℝ s₀ y v =
      s (φ y) * fderiv ℝ (w723876 g p₀ p φ) y v + w723876 g p₀ p φ y * fderiv ℝ s (φ y) (fderiv ℝ φ y v) :=
    DFunLike.congr_fun (((w293067 u₀).mul ((w309973 (w778347 w519931 a' d')).comp y (w293067 t₀))).unique
      ((((w293067 u).comp y (w309973 d)).mul (w309973 (w778347 a₀ a.1 d))).congr_of_eventuallyEq q)) v
  have w := e.self_of_nhds
  have w303567 := w573381 a₀ w519931.1 t₀ u₀ e₀ v
  have w824431 := w573381 a ((congrArg (AnalyticAt ℂ p') w).mp a') t u e₁ (fderiv ℝ φ y v)
  have n₀ := e₀.self_of_nhds.1
  have n₁ := e₁.self_of_nhds.1
  have w353047 := eq_div_of_mul_eq n₀ ((mul_comm _ _).trans q.self_of_nhds)
  have w629055 := eq_div_of_mul_eq n₀ ((mul_comm _ _).trans (eq_sub_of_add_eq w475049))
  simp only [W, w833574, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [w456038, w, w303567, w824431, w629055, w353047]
  field_simp
  ring

variable {J M : Type} [TopologicalSpace M] {G : J → w704041 N} {ε : M → w427199 N} {c c' : w289150 n M} {x : M}
theorem w264126 (h : w478944 G ε c p x) : ∀ᶠ x' in 𝓝 x, w478944 G ε c p x' :=
  (c.open_source.eventually_mem h.1).and ((c.continuousAt h.1).eventually h.2.eventually_nhds)
theorem w102136 [ChartedSpace (E n) M] (h : w660551 c) (h' : w660551 c') (m : x ∈ c.source) (m' : x ∈ c'.source) :
    v159054 (chartAt (E n) x) c' (chartAt (E n) x x) ∘L v159054 c (chartAt (E n) x) (c x) = fderiv ℝ (c' ∘ c.symm) (c x) := by
  have o := mem_chart_source (E n) x
  have a := ((h' x x ⟨m', o⟩).2.restrictScalars ℝ).hasFDerivAt
  have e : chartAt (E n) x x = (chartAt (E n) x ∘ c.symm) (c x) := congrArg _ (c.left_inv m).symm
  refine (HasFDerivAt.congr_of_eventuallyEq (HasFDerivAt.comp (g := c' ∘ (chartAt (E n) x).symm) (c x) (by rw [← e]; exact a)
    ((h x x ⟨m, o⟩).1.restrictScalars ℝ).hasFDerivAt) ?_).fderiv.symm
  exact ((c.tendsto_symm m).eventually ((chartAt (E n) x).open_source.eventually_mem o)).mono fun z w =>
    congrArg c' ((chartAt (E n) x).left_inv w).symm
end w675311.w776185.w358809

open w675311.w776185.w358809 in
theorem w675311.w776185.w531458 : w675311.w776185.w313805 → w675311.w776185.w736837 → w675311.w776185.w709329 := by
  intro fl pt n N d J G₀ G Z₀ Z ε₀ ε Φ g i₀ i h
  choose c₀ c p₀ p h₀ h₁ q₀ q r w942729 using h
  have w445233 : ∀ {e : w289150 n Z₀.M} (e' : w289150 n Z.M) {x}, x ∈ e.source → (e' ∘ Φ ∘ e.symm) (e x) = e' (Φ x) := fun {e} e' _ m =>
    congrArg (fun z => e' (Φ z)) (e.left_inv m)
  refine ⟨fun x => W g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x) ∘L v159054 (chartAt (E n) x) (c₀ x) (chartAt (E n) x x), fun x =>
    ⟨c₀ x, c x, w250974 (p₀ x), w250974 (p x), fun y => -Complex.log (w723876 g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) y *
      (w723876 g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x))⁻¹), h₀ x, h₁ x, (q₀ x).1, (q x).1,
    (Eventually.and (fl n N _ (p₀ x) _ (q₀ x).2.self_of_nhds.1).2.2.1 (i₀.metric _ _ x (h₀ x) (q₀ x))).mono fun y o => by
      rw [o.2]
      exact o.1,
    (Eventually.and (fl n N _ (p x) _ (q x).2.self_of_nhds.1).2.2.1 (i.metric _ _ _ (h₁ x) (q x))).mono fun y o => by
      rw [o.2]
      exact o.1, ?_⟩⟩
  have t := (c₀ x).tendsto_symm (q₀ x).1
  have w575353 : w723876 g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x) ≠ 0 := by
    rw [w723876, w445233 _ (q₀ x).1]
    exact mul_ne_zero (r x) (inv_ne_zero (w342563 (w385314 (q₀ x).2.self_of_nhds.1)))
  have cr := (w778347 (g := g) (p := p x) (q₀ x).2.self_of_nhds.1 (by rw [w445233 _ (q₀ x).1]; exact (q x).2.self_of_nhds.1.1)
    (w942729 x).self_of_nhds).continuousAt.mul (continuousAt_const (y := (w723876 g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x))⁻¹))
  have m0 : w723876 g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x) * (w723876 g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x))⁻¹ ∈
      Complex.slitPlane := by
    rw [mul_inv_cancel₀ w575353]
    exact Complex.one_mem_slitPlane
  filter_upwards [(c₀ x).eventually_right_inverse' (q₀ x).1, t.eventually (w264126 (q₀ x)),
    t.eventually (Φ.continuous.continuousAt.eventually (w264126 (q x))), w942729 x,
    cr.eventually (Complex.isOpen_slitPlane.eventually_mem m0)] with y e a b s m
  replace m : w723876 g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) y * (w723876 g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) (c₀ x x))⁻¹ ∈ Complex.slitPlane := m
  have r1 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero m)
  have a1 : w566318 (p₀ x) y := (congrArg (w566318 (p₀ x)) e).mp a.2.self_of_nhds.1
  have w093081 := w778347 (g := g) (p := p x) a1 b.2.self_of_nhds.1.1 s
  refine ⟨(((Complex.contDiffAt_log m).restrict_scalars ℝ).comp y (w093081.mul contDiffAt_const)).neg, ?_⟩
  have f := ((Complex.hasDerivAt_log m).comp_hasFDerivAt (f := fun z => w723876 g (p₀ x) (p x) (c x ∘ Φ ∘ (c₀ x).symm) z * _) y
    ((w093081.differentiableAt (by simp)).hasFDerivAt.mul_const _)).neg.fderiv
  rw [smul_smul, mul_inv, inv_mul_cancel_right₀ (inv_ne_zero w575353)] at f
  refine Eq.trans ?_ (congrArg (_ + ·) f.symm)
  obtain ⟨-, t₀, s₀, u₀, e₀⟩ := (pt n N d J _ G₀ ε₀ (c₀ x) (c₀ _) (p₀ x) (p₀ _) _).2 ((pt n N d J _ G₀ ε₀ _ (c₀ x) _ (p₀ x) _).1 a).1
    ((pt n N d J _ G₀ ε₀ _ (c₀ x) _ (p₀ x) _).1 (q₀ _)).1
  obtain ⟨-, t₁, s₁, u₁, e₁⟩ := (pt n N d J _ G ε (c x) (c _) (p x) (p _) _).2 ((pt n N d J _ G ε _ (c x) _ (p x) _).1 b).1
    ((pt n N d J _ G ε _ (c x) _ (p x) _).1 (q _)).1
  have k := w102136 (h₀ x) (h₀ _) a.1 (q₀ _).1
  have t' := (c₀ x).tendsto_symm a.1
  rw [e] at t₀ u₀ e₀ k t'
  refine ((ContinuousLinearMap.comp_assoc _ _ _).trans (congrArg _ k)).trans (w366804 (τ₀ := c₀ ((c₀ x).symm y) ∘ (c₀ x).symm)
    (φ := c x ∘ Φ ∘ (c₀ x).symm) a1 b.2.self_of_nhds.1 (q₀ _).2.self_of_nhds.1 ?_ t₀ t₁ u₀ u₁ s (w942729 _).self_of_nhds ?_ e₀ e₁ r1)
  · exact (congrArg (AnalyticAt ℂ _) (w445233 _ (q₀ _).1)).mpr (q _).2.self_of_nhds.1.1
  · filter_upwards [t'.eventually (w264126 (q₀ _)), t'.eventually (Φ.continuous.continuousAt.eventually (w264126 b))] with z v w
    exact (w445233 _ v.1).trans (congrArg (c ((c₀ x).symm y)) ((c x).left_inv w.1).symm)
