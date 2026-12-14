import P.M21129

noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace w675311.w776185
namespace w544509
variable {n : ℕ} {A X Y : E n →L[ℝ] E n}
theorem w097765 (X : E n →L[ℝ] E n) (v : E n) : v034485 X v = (1 / 2 : ℝ) • (X v + I • X (I • v)) := rfl
theorem w803831 (X Y : E n →L[ℝ] E n) : v034485 (X - Y) = v034485 X - v034485 Y := ContinuousLinearMap.ext fun v => by
  simp only [w097765, ContinuousLinearMap.sub_apply, smul_sub, smul_add]
  abel
theorem w970462 (X Y : E n →L[ℝ] E n) : v034485 (X + Y) = v034485 X + v034485 Y := ContinuousLinearMap.ext fun v => by
  simp only [w097765, ContinuousLinearMap.add_apply, smul_add]
  abel
theorem w513264 (h : w368574 A) : v034485 A = 0 := ContinuousLinearMap.ext fun v => by
  rw [w097765, h v, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel, smul_zero, ContinuousLinearMap.zero_apply]
theorem w334732 (h : w368574 A) (X : E n →L[ℝ] E n) : v034485 (A ∘L X) = A ∘L v034485 X := ContinuousLinearMap.ext fun v => by
  simp only [w097765, ContinuousLinearMap.comp_apply, map_smul, map_add, h _]
theorem w082931 {f : E n → E n} {y : E n} (h : DifferentiableAt ℂ f y) : w368574 (fderiv ℝ f y) := fun v => by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact (fderiv ℂ f y).map_smul I v
theorem v537254 {τ W W' : E n → E n} {y : E n} (a : AnalyticAt ℂ τ y) (w : DifferentiableAt ℝ W y) (w' : DifferentiableAt ℝ W' (τ y))
    (h : DifferentiableAt ℂ (fun y => W' (τ y) - fderiv ℝ τ y (W y)) y) : v034485 (fderiv ℝ W' (τ y) ∘L fderiv ℝ τ y) = fderiv ℝ τ y ∘L v034485 (fderiv ℝ W y) := by
  have e : fderiv ℝ τ =ᶠ[𝓝 y] ContinuousLinearMap.restrictScalarsL ℂ (E n) (E n) ℝ ℝ ∘ fderiv ℂ τ :=
    a.eventually_analyticAt.mono fun z b => (b.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv
  have d := ((ContinuousLinearMap.restrictScalarsL ℂ (E n) (E n) ℝ ℝ).hasFDerivAt.comp y (a.fderiv.differentiableAt.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq e
  have g := (w'.hasFDerivAt.comp y (a.differentiableAt.restrictScalars ℝ).hasFDerivAt).fun_sub (d.clm_apply w.hasFDerivAt)
  have z := w513264 (w082931 h)
  rw [show fderiv ℝ (fun y => W' (τ y) - fderiv ℝ τ y (W y)) y = _ from g.fderiv, w803831, w970462, w334732 (w082931 a.differentiableAt), sub_eq_zero] at z
  rw [z, w513264 (A := ContinuousLinearMap.flip _ _), add_zero]
  intro v
  show fderiv ℂ (fderiv ℂ τ) y (I • v) (W y) = I • fderiv ℂ (fderiv ℂ τ) y v (W y)
  rw [map_smul, ContinuousLinearMap.smul_apply]
variable {M : Type} [TopologicalSpace M] {c c' c'' : w289150 n M} {x : M}
theorem ev (m : x ∈ c.source) (m' : x ∈ c'.source) : ∀ᶠ y in 𝓝 (c x), y ∈ c.target ∧ c.symm y ∈ c'.source :=
  Eventually.and (c.open_target.mem_nhds (c.map_source m)) ((c.tendsto_symm m).eventually (c'.open_source.mem_nhds m'))
theorem w822515 (m : x ∈ c.source) (m' : x ∈ c'.source) (c'' : w289150 n M) : c'' ∘ c.symm =ᶠ[𝓝 (c x)] (c'' ∘ c'.symm) ∘ c' ∘ c.symm :=
  (ev m m').mono fun _ h => congrArg c'' (c'.left_inv h.2).symm
theorem w511638 (m : x ∈ c.source) (c' : w289150 n M) : (c' ∘ c.symm) (c x) = c' x := congrArg c' (c.left_inv m)
theorem w029318 (m : x ∈ c.source) : v159054 c c (c x) = .id ℝ _ :=
  (EventuallyEq.fderiv_eq (f := id) (c.eventually_right_inverse' m)).trans fderiv_id
variable [ChartedSpace (E n) M]
theorem w301269 (h : w660551 c) (h' : w660551 c') (m : x ∈ c.source) (m' : x ∈ c'.source) : DifferentiableAt ℂ (c' ∘ c.symm) (c x) :=
  (DifferentiableAt.comp (c x) ((w511638 m _).symm ▸ (h' x x ⟨m', mem_chart_source _ x⟩).2) (h x x ⟨m, mem_chart_source _ x⟩).1).congr_of_eventuallyEq
    (w822515 m (mem_chart_source _ x) c')
theorem w499379 (h : w660551 c) (h' : w660551 c') (m : x ∈ c.source) (m' : x ∈ c'.source) : w608761 (c' ∘ c.symm) (c x) := (ev m m').mono fun y p => by
  have := w301269 h h' (c.map_target p.1) p.2
  rwa [c.right_inv p.1] at this
theorem v113546 (h : w660551 c) (h' : w660551 c') (h'' : w660551 c'') (m : x ∈ c.source) (m' : x ∈ c'.source) (m'' : x ∈ c''.source) :
    v159054 c' c'' (c' x) ∘L v159054 c c' (c x) = v159054 c c'' (c x) := by
  rw [v159054, v159054, v159054, (w822515 m m' c'').fderiv_eq, fderiv_comp (c x) ((w511638 m c').symm ▸ (w301269 h' h'' m' m'').restrictScalars ℝ) ((w301269 h h' m m').restrictScalars ℝ), w511638 m]
theorem w613781 (p : w660551 (chartAt (E n) x)) (h : w660551 c) (h' : w660551 c') (m : x ∈ c.source) (m' : x ∈ c'.source) : w255332 c (c x) ∘L toP c' (c' x) = v159054 c' c (c' x) := by
  rw [w255332, toP, c.left_inv m, c'.left_inv m', v113546 h' p h m' (mem_chart_source _ x) m]

theorem _root_.w675311.w776185.w664797 : v714409 → v947285 := by
  intro w464246 n Z 𝓦 H
  refine ⟨fun h => ?_, fun h μ μ' ex => ?_⟩
  · have : ∀ x, ∃ (c' : w289150 n Z.M) (W' : E n → E n), ∀ c W, 𝓦 c W x → 𝓦 c' W' x := fun x => by
      by_cases q : ∃ c W, 𝓦 c W x
      · obtain ⟨c, W, q⟩ := q
        exact ⟨c, W, fun _ _ _ => q⟩
      · exact ⟨chartAt _ x, 0, fun c W r => absurd ⟨c, W, r⟩ q⟩
    choose k V hk using this
    refine ⟨fun x => toP (k x) (k x x) ∘L fderiv ℝ (V x) (k x x) ∘L w255332 (k x) (k x x), fun c W x q => ?_⟩
    obtain ⟨p, m, e⟩ := H c W x q
    refine ⟨p, m, (e.and (ev m m)).mono fun y ⟨⟨s, q⟩, t, m₀⟩ => ⟨s, ?_⟩⟩
    obtain ⟨z, m, rfl⟩ : ∃ z ∈ c.source, c z = y := ⟨_, m₀, c.right_inv t⟩
    rw [c.left_inv m] at q
    obtain ⟨p', m', e'⟩ := H _ _ z (hk z c W q)
    have r := v537254 (w464246 n _ _ _ (w499379 p p' m m')) (s.differentiableAt (by simp)) ((w511638 m (k z)).symm ▸ e'.self_of_nhds.1.differentiableAt (by simp))
      (h c W _ _ z q (hk z c W q)).self_of_nhds
    rw [w511638 m] at r
    have u : w225892 (fun x => toP (k x) (k x x) ∘L fderiv ℝ (V x) (k x x) ∘L w255332 (k x) (k x x)) c (c z) = v159054 (k z) c (k z z) ∘L fderiv ℝ (V z) (k z z) ∘L v159054 c (k z) (c z) := by
      rw [w225892, c.left_inv m, ← w613781 (Z.w499379 z) p p' m m', ← w613781 (Z.w499379 z) p' p m' m]
      rfl
    rw [u, w334732 (A := v159054 _ _ _) (w082931 (w301269 p' p m' m)), show v034485 (_ ∘L v159054 c (k z) (c z)) = v159054 c (k z) (c z) ∘L _ from r, ← ContinuousLinearMap.comp_assoc,
      v113546 p p' p m m' m, w029318 m, ContinuousLinearMap.id_comp]
  · choose k V V' l l' q using ex
    refine ⟨fun x => toP (k x) (k x x) ((V x - V' x) (k x x)), fun x => ⟨k x, (l x).1, (l x).2.1, ?_⟩⟩
    have e : w996800 (fun x => toP (k x) (k x x) ((V x - V' x) (k x x))) (k x) =ᶠ[𝓝 (k x x)] V x - V' x :=
      ((H _ _ x (q x)).2.2.and (ev (l x).2.1 (l x).2.1)).mono fun y ⟨⟨_, r⟩, t, m₀⟩ => by
        obtain ⟨z, m, rfl⟩ : ∃ z ∈ (k x).source, k x z = y := ⟨_, m₀, (k x).right_inv t⟩
        rw [(k x).left_inv m] at r
        rw [w996800, (k x).left_inv m, h _ _ _ _ z (q z) r, ← w613781 (Z.w499379 z) (l x).1 (l z).1 m (l z).2.1]
        rfl
    filter_upwards [e.eventuallyEq_nhds, (l x).2.2, (l' x).2.2] with y e a b
    refine ⟨(a.1.sub b.1).congr_of_eventuallyEq e, ?_⟩
    rw [e.fderiv_eq, fderiv_sub (a.1.differentiableAt (by simp)) (b.1.differentiableAt (by simp)), w803831, ← a.2, ← b.2, ← w803831, w225892, w225892, w225892, Pi.sub_apply,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]

end w544509
end w675311.w776185
