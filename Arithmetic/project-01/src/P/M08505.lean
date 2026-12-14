import P.M20449

set_option autoImplicit false
noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace w675311.w776185
namespace w447439
variable {n : ℕ}

def v811181 (A : E n →L[ℝ] E n) : ℂ := (v511422 (A - v034485 A)).det

theorem v957874 (X : E n →L[ℝ] E n) : w368574 (X - v034485 X) := fun y => by
  have e : I • I • y = -y := by rw [smul_smul, I_mul_I, neg_one_smul]
  funext i
  simp only [v034485, w473444, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, e, map_neg, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    Pi.neg_apply, smul_eq_mul, real_smul]
  push_cast
  linear_combination (1 / 2 * X (I • y) i) * I_mul_I

theorem w774517 : v511422 (.id ℝ (E n)) = 1 := by
  ext i j
  simp [v511422, Pi.single_apply, Matrix.one_apply]

theorem v046139 : Continuous (v811181 : (E n →L[ℝ] E n) → ℂ) := by
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  have h : ∀ v : E n, Continuous fun A : E n →L[ℝ] E n => A v := fun v => continuous_id.clm_apply continuous_const
  exact (continuous_apply i).comp ((h _).sub (((h _).add ((w473444 n).continuous.comp (h _))).const_smul (1 / 2 : ℝ)))

section
variable (g : w175199)
include g
theorem w826255 {A : E n →L[ℝ] E n} (h : w368574 A) (X : E n →L[ℝ] E n) : v811181 (A ∘L X) = (v511422 A).det * v811181 X := by
  obtain ⟨-, -, a, b, -⟩ := (g n).1 A h
  rw [v811181, (b X).1, ← ContinuousLinearMap.comp_sub, a, Matrix.det_mul, v811181]
theorem w634454 {A : E n →L[ℝ] E n} (h : w368574 A) (X : E n →L[ℝ] E n) : v811181 (X ∘L A) = v811181 X * (v511422 A).det := by
  rw [v811181, (((g n).1 A h).2.2.2.1 X).2, ← ContinuousLinearMap.sub_comp, ((g n).1 _ (v957874 X)).2.2.1, Matrix.det_mul, v811181]
theorem w859555 : v811181 (.id ℝ (E n)) = 1 := by
  rw [v811181, ((g n).1 (.id ℝ _) fun _ => rfl).2.2.2.2.1, sub_zero, w774517, Matrix.det_one]
end

variable {Z₀ Z : w990568 n}
def v426578 (Φ : Z₀.M ≃ₜ Z.M) (x : Z₀.M) : ℂ :=
  v811181 (fderiv ℝ (chartAt (E n) (Φ x) ∘ Φ ∘ (chartAt (E n) x).symm) (chartAt (E n) x x))

theorem w869458 (g : w175199) (d : w361255) (x : Z.M) : v426578 (Homeomorph.refl Z.M) x = 1 := by
  have := ((d n Z).2.1 x).1
  rw [toP, (chartAt (E n) x).left_inv (mem_chart_source _ x)] at this
  exact (congrArg v811181 this).trans (w859555 g)

theorem v807956 (g : w175199) (d : w361255) (Φ : Z₀.M ≃ₜ Z.M) {c₀ : w289150 n Z₀.M} {c : w289150 n Z.M} (h₀ : w660551 c₀) (h : w660551 c)
    {x : Z₀.M} (m₀ : x ∈ c₀.source) {ψ : E n → E n} {A : E n →L[ℝ] E n} (hψ : HasFDerivAt ψ A (c₀ x))
    (e : ∀ᶠ y in 𝓝 (c₀ x), Φ (c₀.symm y) ∈ c.source ∧ c (Φ (c₀.symm y)) = ψ y) :
    v426578 Φ x * (v511422 (toP c₀ (c₀ x))).det = (v511422 (toP c (c (Φ x)))).det * v811181 A := by
  obtain ⟨m, e₀⟩ := e.self_of_nhds
  rw [c₀.left_inv m₀] at m e₀
  have p := mem_chart_source (E n) x
  have li := (chartAt (E n) x).left_inv p
  have d1 : HasFDerivAt (c₀ ∘ (chartAt (E n) x).symm) (w255332 c₀ (c₀ x)) (chartAt (E n) x x) := by
    rw [w255332, c₀.left_inv m₀]
    exact ((h₀ x x ⟨m₀, p⟩).2.restrictScalars ℝ).hasFDerivAt
  have d2 : HasFDerivAt (chartAt (E n) (Φ x) ∘ c.symm) (toP c (c (Φ x))) (c (Φ x)) := by
    rw [toP, c.left_inv m]
    exact ((h (Φ x) (Φ x) ⟨m, mem_chart_source _ _⟩).1.restrictScalars ℝ).hasFDerivAt
  have d3 := HasFDerivAt.comp (g := ψ) (g' := A) _ (by rwa [Function.comp_apply, li]) d1
  have w485701 := HasFDerivAt.comp (g := chartAt (E n) (Φ x) ∘ c.symm) (g' := toP c (c (Φ x))) _
    (by rwa [Function.comp_apply, Function.comp_apply, li, ← e₀]) d3
  have t := (chartAt (E n) x).tendsto_symm p
  have q : chartAt (E n) (Φ x) ∘ Φ ∘ (chartAt (E n) x).symm =ᶠ[𝓝 (chartAt (E n) x x)]
      (chartAt (E n) (Φ x) ∘ c.symm) ∘ ψ ∘ c₀ ∘ (chartAt (E n) x).symm := by
    filter_upwards [t.eventually (c₀.open_source.mem_nhds m₀), t.eventually ((c₀.continuousAt m₀).eventually e)] with z a b
    rw [c₀.left_inv a] at b
    simp only [Function.comp_apply]
    rw [← b.2, c.left_inv b.1]
  obtain ⟨s₀, l₀⟩ := (d n Z₀).1 c₀ h₀
  have l := (l₀ _ (c₀.map_source m₀)).2
  rw [v426578, q.fderiv_eq, w485701.fderiv, w826255 g (((d n Z).1 c h).2 _ (c.map_source m)).1, w634454 g l, mul_assoc, mul_assoc,
    ← Matrix.det_mul, ← ((g n).1 _ l).2.2.1, ((d n Z₀).2.2.1 c₀ s₀ _ (c₀.map_source m₀)).2.1, w774517, Matrix.det_one, mul_one]

def w767388 (a : ℕ) (Γ₀ : Z₀.M → ℂ) (Γ : Z.M → ℂ) (Φ : Z₀.M ≃ₜ Z.M) (x : Z₀.M) : Prop :=
  ∃ (c₀ : w289150 n Z₀.M) (c : w289150 n Z.M) (l r : Z₀.M → ℂ), w660551 c₀ ∧ w660551 c ∧ x ∈ c₀.source ∧ Φ x ∈ c.source ∧
    ContinuousAt l x ∧ ContinuousAt r x ∧ 0 < (r x).re ∧ ∀ᶠ x' in 𝓝 x, v426578 Φ x' * (v511422 (toP c₀ (c₀ x'))).det =
      (v511422 (toP c (c (Φ x')))).det * l x' ∧ (v511422 (toP c₀ (c₀ x'))).det ≠ 0 ∧ v426578 Φ x' ^ a * Γ (Φ x') / Γ₀ x' = r x'

theorem v485831 {a : ℕ} {Γ₀ : Z₀.M → ℂ} {Γ : Z.M → ℂ} {Φ : Z₀.M ≃ₜ Z.M} (p : w145366 a Z₀ Γ₀) (h : ∀ x, w767388 a Γ₀ Γ Φ x) :
    w813107 a Γ₀ Γ Φ := by
  have d0 : ∀ x, v426578 Φ x ≠ 0 := fun x z => by
    obtain ⟨_, _, _, _, -, -, -, -, -, -, w575353, e⟩ := h x
    rw [← e.self_of_nhds.2.2, z, zero_pow p.1.ne', zero_mul, zero_div] at w575353
    exact lt_irrefl _ w575353
  refine ⟨fun x => (v426578 Φ x ^ a * Γ (Φ x) / Γ₀ x) ^ (a⁻¹ : ℂ) / v426578 Φ x, fun x => ⟨?_, ?_⟩⟩
  · have := (p.2 x).1
    have := d0 x
    rw [div_pow, cpow_nat_inv_pow _ p.1.ne']
    field_simp
  obtain ⟨c₀, c, l, r, h₀, h₁, m₀, m, cl, cr, w575353, e⟩ := h x
  have w702372 : ∀ᶠ x' in 𝓝 x, l x' ≠ 0 := e.mono fun x' q => right_ne_zero_of_mul (q.1 ▸ mul_ne_zero (d0 x') q.2.1)
  refine ⟨c₀, c, h₀, h₁, m₀, m,
    ((cr.cpow (continuousAt_const (y := (a⁻¹ : ℂ))) (Or.inl w575353)).div cl w702372.self_of_nhds).congr ?_⟩
  filter_upwards [e, w702372] with x' q z
  obtain ⟨w087246, w105579, w358612⟩ := q
  have := d0 x'
  rw [w358612, Pi.div_apply, mul_div_assoc', div_div, w087246, mul_div_mul_left _ _ (left_ne_zero_of_mul (w087246 ▸ mul_ne_zero this w105579))]

end w447439
open w447439

theorem w979968 : v285448 → w871099 → w114228 := by
  intro K w579066 n a B _ _ _ O Z s Φ Γ hs hp H
  have w603763 := hp s s.2
  refine (isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun t x => ∀ ht : t ∈ O, w767388 a (Γ s) (Γ t) (Φ ⟨t, ht⟩) x) fun x _ => ?_).mono
      fun t h ht => v485831 w603763 fun x => h x trivial ht
  obtain ⟨D, c₀, c, φ, F, w647082, w563522, h₀, hc, w848444, cF, m, w401937, e⟩ := H x
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : E n × B → ℂ, Λ = fun q => v811181 (fderiv ℝ φ q ∘L ContinuousLinearMap.inl ℝ (E n) B) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : E n × B → ℂ, R = fun q => F q * Λ q ^ a / w377796 a (Γ s) c₀ q.1 := ⟨_, rfl⟩
  have w525859 : ∀ q ∈ D, ContinuousAt Λ q := fun q h => hΛ ▸ (v046139.comp_continuousOn
    ((w848444.continuousOn_fderiv_of_isOpen w647082 (by simp)).clm_comp continuousOn_const)).continuousAt (w647082.mem_nhds h)
  have w229224 : ∀ x' ∈ c₀.source, ∀ t, (c₀ x', t) ∈ D → ContinuousAt R (c₀ x', t) := fun x' m t h => by
    obtain ⟨u, v, -⟩ := (w579066 n a _ _ w603763).1 c₀ x' h₀ m
    rw [hR]
    exact ((cF.continuousAt (w647082.mem_nhds h)).mul ((w525859 _ h).pow a)).div
      (ContinuousAt.comp (g := w377796 a (Γ s) c₀) (f := Prod.fst) (x := (c₀ x', t)) u.self_of_nhds.continuousAt continuousAt_fst) v
  have key : ∀ (t : O), ∀ x' ∈ c₀.source, (c₀ x', t.1) ∈ D → v426578 (Φ t) x' * (v511422 (toP c₀ (c₀ x'))).det =
      (v511422 (toP (c t) (c t (Φ t x')))).det * Λ (c₀ x', t.1) ∧ (v511422 (toP c₀ (c₀ x'))).det ≠ 0 ∧
        v426578 (Φ t) x' ^ a * Γ t (Φ t x') / Γ s x' = R (c₀ x', t.1) := fun t x' m h => by
    have k := v807956 K.w400965 K.D1 (Φ t) h₀ (hc t) m (ψ := fun y => φ (y, t.1))
      (HasFDerivAt.comp (g := φ) (f := fun y => (y, t.1)) (c₀ x')
        ((w848444.contDiffAt (w647082.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_left _ _))
      (((Continuous.prodMk_left t.1).continuousAt.eventually (w647082.mem_nhds h)).mono fun y z => ⟨(e t y z).1, (e t y z).2.1⟩)
    replace k : v426578 (Φ t) x' * (v511422 (toP c₀ (c₀ x'))).det = (v511422 (toP (c t) (c t (Φ t x')))).det * Λ (c₀ x', t.1) := by
      rw [hΛ]
      exact k
    have v' : (v511422 (toP c₀ (c₀ x'))).det ^ a ≠ 0 := left_ne_zero_of_mul ((w579066 n a _ _ w603763).1 c₀ x' h₀ m).2.1
    obtain ⟨e1, e2, w694113⟩ := e t _ h
    rw [c₀.left_inv m] at e1 e2
    refine ⟨k, fun z => v' (by rw [z, zero_pow w603763.1.ne']), ?_⟩
    rw [hR]
    simp only
    rw [← w694113, ← e2, w377796, w377796, c₀.left_inv m, (c t).left_inv e1, mul_right_comm, ← mul_pow, ← k, mul_pow, mul_comm (v426578 _ _ ^ a) (_ ^ a),
      mul_assoc, mul_div_mul_left _ _ v']
  have r1 : R (c₀ x, s.1) = 1 := by
    rw [← (key s x m w401937).2.2, hs, w869458 K.w400965 K.D1, one_pow, one_mul]
    exact div_self (w603763.2 x).1
  have T₀ : Tendsto (fun z : B × (Z s).M => z.2) (𝓝 (s.1, x)) (𝓝 x) := continuousAt_snd
  have T₁ : Tendsto (fun z : B × (Z s).M => z.1) (𝓝 (s.1, x)) (𝓝 s.1) := continuousAt_fst
  have T : Tendsto (fun z : B × (Z s).M => (c₀ z.2, z.1)) (𝓝 (s.1, x)) (𝓝 (c₀ x, s.1)) :=
    ((c₀.continuousAt m).tendsto.comp T₀).prodMk_nhds T₁
  have pos : ∀ᶠ q in 𝓝 (c₀ x, s.1), 0 < (R q).re :=
    (continuous_re.continuousAt.comp (w229224 x m _ w401937)).tendsto.eventually_const_lt (by rw [Function.comp_apply, r1]; exact zero_lt_one)
  filter_upwards [T₀.eventually (c₀.open_source.mem_nhds m), T.eventually (w647082.mem_nhds w401937), T.eventually pos]
    with z m' h w575353 ht
  have T' : ContinuousAt (fun x' => (c₀ x', z.1)) z.2 := (c₀.continuousAt m').prodMk continuousAt_const
  refine ⟨c₀, c ⟨_, ht⟩, fun x' => Λ (c₀ x', z.1), fun x' => R (c₀ x', z.1), h₀, hc _, m', ?_,
    (w525859 _ h).tendsto.comp T', (w229224 _ m' _ h).tendsto.comp T', w575353, ?_⟩
  · have := (e ⟨_, ht⟩ _ h).1
    rwa [c₀.left_inv m'] at this
  · filter_upwards [c₀.open_source.mem_nhds m', T'.eventually (w647082.mem_nhds h)] with x' a b
    exact key ⟨_, ht⟩ x' a b

end w675311.w776185
