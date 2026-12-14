import Mathlib

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w399838.v999912.w839784
open Complex Metric Filter Topology Set Polynomial Function.Periodic
open scoped Real
variable {c : ℂ} {ρ : ℝ}

theorem w685942 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → F} (d : ∀ s ∈ closedBall c ρ, DifferentiableAt ℂ f s) :
    DiffContOnCl ℂ f (ball c ρ) :=
  DifferentiableOn.diffContOnCl fun s u => (d s (closure_ball_subset_closedBall u)).differentiableWithinAt
theorem w382937 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → F} (p : 0 < ρ) (d : ∀ s ∈ closedBall c ρ, DifferentiableAt ℂ f s)
    {C : ℝ} (h : ∀ s ∈ sphere c ρ, ‖f s‖ ≤ C) : ∀ s ∈ closedBall c ρ, ‖f s‖ ≤ C := fun _ u =>
  norm_le_of_forall_mem_frontier_norm_le isBounded_ball (w685942 d) (fun s v => h s (frontier_ball_subset_sphere v))
    ((closure_ball c p.ne').ge u)
section
variable {E : Type} [TopologicalSpace E] {r : E → ℂ → ℂ} (p : 0 < ρ)
  (a : ∀ w, ∀ s ∈ closedBall c ρ, ContinuousAt r.uncurry (w, s) ∧ DifferentiableAt ℂ (r w) s)
include p a
theorem w005232 {w₀} (n : ∀ s ∈ sphere c ρ, r w₀ s ≠ 0) (h : ∃ᶠ w in 𝓝 w₀, ∀ s ∈ closedBall c ρ, r w s ≠ 0) :
    ∀ s ∈ closedBall c ρ, r w₀ s ≠ 0 := fun s u z => by
  obtain ⟨m, m0, hm⟩ := (isCompact_sphere c ρ).exists_forall_le' (f := fun s => ‖r w₀ s‖) (fun s v =>
    (a w₀ s (sphere_subset_closedBall v)).2.continuousAt.norm.continuousWithinAt) fun s v => norm_pos_iff.2 (n s v)
  obtain ⟨w, h1, h2, h3⟩ := (h.and_eventually (((isCompact_sphere c ρ).eventually_forall_of_forall_eventually
    (P := fun w s => m / 2 < ‖r w s‖) fun s v => continuousAt_const.eventually_lt (a w₀ s (sphere_subset_closedBall v)).1.norm
      ((half_lt_self m0).trans_le (hm s v))).and (((a w₀ s u).1.norm.comp (f := (·, s)) (by fun_prop)).eventually_lt
        (g := fun _ => m / 2) continuousAt_const ((norm_eq_zero.2 z).trans_lt (half_pos m0))))).exists
  have := w382937 p (f := fun s => (r w s)⁻¹) (fun s v => (a w s v).2.inv (h1 s v)) (C := (m / 2)⁻¹) (fun s v =>
    (norm_inv _).trans_le (inv_anti₀ (half_pos m0) (h2 s v).le)) s u
  rw [norm_inv, inv_le_inv₀ (norm_pos_iff.2 (h1 s u)) (half_pos m0)] at this
  exact this.not_gt h3
theorem w860678 [PreconnectedSpace E] (n : ∀ w, ∀ s ∈ sphere c ρ, r w s ≠ 0) {w₀} (h : ∀ s ∈ closedBall c ρ, r w₀ s ≠ 0) (w) :
    ∀ s ∈ closedBall c ρ, r w s ≠ 0 :=
  (IsClopen.eq_univ (s := {w | ∀ s ∈ closedBall c ρ, r w s ≠ 0}) ⟨isClosed_iff_frequently.2 fun w => w005232 p a (n w),
    isOpen_iff_mem_nhds.2 fun w u => (isCompact_closedBall c ρ).eventually_forall_of_forall_eventually (P := fun w s => r w s ≠ 0)
      fun s v => (a w s v).1.eventually_ne (u s v)⟩ ⟨w₀, h⟩).ge (mem_univ w)
end

structure w806956 (N : ℕ) (ι : Type) [Fintype ι] where
  Ω : Set (Fin N → ℂ)
  Ψ : (Fin N → ℂ) → ι → ℂ
  Λ : (ι → ℂ) →L[ℂ] Fin N → ℂ
  op : IsOpen Ω ∧ Convex ℝ Ω ∧ Bornology.IsBounded Ω
  w464246 : Differentiable ℂ Ψ ∧ ∀ v, Λ (Ψ v) = v
variable {N : ℕ} {ι : Type} [Fintype ι] (K : w806956 N ι)
def v558972 (f : Option ι → ℂ) : ι → ℂ := (f none)⁻¹ • f ∘ some
def w161820 (f : Option ι → ℂ) : Prop := f none ≠ 0 ∧ v558972 f ∈ K.Ψ '' K.Ω
variable {K}
omit [Fintype ι] in
theorem w583950 {t : ℂ} (h : t ≠ 0) (f : Option ι → ℂ) : v558972 (t • f) = v558972 f := funext fun i => by
  show (t * f none)⁻¹ * (t * f i) = (f none)⁻¹ * f i
  rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ h, one_mul]
theorem w036724 {t : ℂ} (h : t ≠ 0) {f} : w161820 K (t • f) ↔ w161820 K f := and_congr (mul_ne_zero_iff_left h) (by rw [w583950 h])
theorem w717964 {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f : Y → Option ι → ℂ} {y} (a : AnalyticAt ℂ f y) (n : f y none ≠ 0) :
    AnalyticAt ℂ (fun y => v558972 (f y)) y := .pi fun i => ((analyticAt_pi_iff.1 a none).inv n).mul (analyticAt_pi_iff.1 a (some i))
theorem w668094 (K : w806956 N ι) : ∃ C : ℝ, 0 < C ∧ ∀ f, w161820 K f → ‖f‖ ≤ C * ‖f none‖ := by
  obtain ⟨C, h⟩ := K.op.2.2.isCompact_closure.exists_bound_of_continuousOn K.w464246.1.continuous.continuousOn
  refine ⟨|C| + 1, by positivity, fun f ⟨n, v, m, e⟩ => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun o => o.rec
    (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_left (abs_nonneg C))) fun i => ?_⟩
  rw [← mul_inv_cancel_left₀ n (f i), norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((((norm_le_pi_norm (v558972 f) i).trans_eq (congrArg norm e.symm)).trans
    ((h v (subset_closure m)).trans (le_abs_self C))).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)
theorem w026007 (p : 0 < ρ) {Φ : ℂ → ι → ℂ} (d : ∀ s ∈ closedBall c ρ, DifferentiableAt ℂ Φ s) {T} (t1 : T ⊆ sphere c ρ)
    (t2 : sphere c ρ ⊆ closure T) (h : ∀ s ∈ T, Φ s ∈ K.Ψ '' K.Ω) : ∀ s ∈ ball c ρ, Φ s ∈ K.Ψ '' K.Ω := fun s u => by
  have m : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (g : (ι → ℂ) → F) (C : ℝ), Differentiable ℂ g →
      (∀ v ∈ K.Ω, ‖g (K.Ψ v)‖ ≤ C) → ∀ s ∈ closedBall c ρ, ‖g (Φ s)‖ ≤ C := fun g C a b =>
    w382937 p (fun s v => (a _).comp s (d s v)) fun s v => ContinuousWithinAt.closure_le (t2 v) ((a _).comp s
      (d s (sphere_subset_closedBall v))).continuousAt.norm.continuousWithinAt continuousWithinAt_const fun t w =>
        (h t w).elim fun v e => (congrArg (fun x => ‖g x‖) e.2.symm).trans_le (b v e.1)
  refine ⟨K.Λ (Φ s), by_contra fun n => ?_, sub_eq_zero.1 (norm_le_zero_iff.1 (m (fun x => K.Ψ (K.Λ x) - x) 0
    ((K.w464246.1.comp K.Λ.differentiable).sub differentiable_id) (fun v _ => by rw [K.w464246.2, sub_self, norm_zero]) s (ball_subset_closedBall u)))⟩
  obtain ⟨f, hf⟩ := RCLike.geometric_hahn_banach_open_point (𝕜 := ℂ) K.op.2.1 K.op.1 n
  have a : Differentiable ℂ fun x => exp (f (K.Λ x)) := (f.differentiable.comp K.Λ.differentiable).cexp
  have b : ∀ v ∈ K.Ω, ‖exp (f (K.Λ (K.Ψ v)))‖ < ‖exp (f (K.Λ (Φ s)))‖ := fun v w => by
    rw [K.w464246.2, norm_exp, norm_exp]; exact Real.exp_lt_exp.2 (hf v w)
  obtain ⟨t, ht⟩ := closure_nonempty_iff.1 ((NormedSpace.sphere_nonempty.2 p.le).mono t2)
  obtain ⟨v, w, e⟩ := h t ht
  exact (b v w).ne ((congrArg (fun x => ‖exp (f (K.Λ x))‖) e).trans (norm_eqOn_closure_of_isPreconnected_of_isMaxOn
    (convex_ball c ρ).isPreconnected isOpen_ball (w685942 fun s v => (a _).comp s (d s v)) u
    (fun s' v => m _ _ a (fun v w => (b v w).le) s' (ball_subset_closedBall v)) ((closure_ball c p.ne').ge (sphere_subset_closedBall (t1 ht)))))
theorem w566004 {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {S : Set Y} (cn : IsPreconnected S) (p : 0 < ρ) {f : Y × ℂ → Option ι → ℂ}
    (a : AnalyticOnNhd ℂ f (S ×ˢ closedBall c ρ)) {T} (t1 : T ⊆ sphere c ρ) (t2 : sphere c ρ ⊆ closure T)
    (h : ∀ w ∈ S, (∀ s ∈ sphere c ρ, f (w, s) none ≠ 0) ∧ ∀ s ∈ T, w161820 K (f (w, s))) {w₀} (m : w₀ ∈ S)
    (h₀ : ∀ s ∈ closedBall c ρ, f (w₀, s) none ≠ 0) : ∀ w ∈ S, ∀ s ∈ ball c ρ, w161820 K (f (w, s)) := fun w u s v =>
  have := isPreconnected_iff_preconnectedSpace.1 cn
  have b : ∀ w ∈ S, ∀ s ∈ closedBall c ρ, AnalyticAt ℂ (fun s => f (w, s)) s := fun w u s v =>
    (a (w, s) ⟨u, v⟩).comp (analyticAt_const.prod analyticAt_id)
  have n := w860678 (r := fun (w : S) s => f (w, s) none) p (fun w s v => ⟨(analyticAt_pi_iff.1 (a (w, s) ⟨w.2, v⟩) none).continuousAt.comp
    (f := fun q : S × ℂ => (q.1.1, q.2)) (x := (w, s)) ((continuous_subtype_val.prodMap continuous_id).continuousAt), (analyticAt_pi_iff.1 (b w w.2 s v) none).differentiableAt⟩)
    (fun w => (h w w.2).1) (w₀ := ⟨w₀, m⟩) h₀ ⟨w, u⟩
  ⟨n s (ball_subset_closedBall v), w026007 p (fun s v => (w717964 (b w u s v) (n s v)).differentiableAt) t1 t2 (fun s v => ((h w u).2 s v).2) s v⟩

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (S : Set Y)
def w321541 : Subalgebra ℂ (Y → ℂ) where
  carrier := {f | AnalyticOnNhd ℂ f S}
  mul_mem' a b := a.mul b
  add_mem' a b := a.add b
  algebraMap_mem' _ := analyticOnNhd_const
def ev (y : Y) : w321541 S →+* ℂ := (Pi.evalRingHom _ y).comp (w321541 S).val.toRingHom
def w238084 : Subalgebra ℂ (Y × ℂ → ℂ) where
  carrier := {f | ∃ Q : Polynomial (w321541 S), ∀ q, f q = Q.eval₂ (ev S q.1) q.2}
  mul_mem' := fun ⟨P, a⟩ ⟨Q, b⟩ => ⟨P * Q, fun q => (congrArg₂ (· * ·) (a q) (b q)).trans (eval₂_mul _ _).symm⟩
  add_mem' := fun ⟨P, a⟩ ⟨Q, b⟩ => ⟨P + Q, fun q => (congrArg₂ (· + ·) (a q) (b q)).trans (eval₂_add _ _).symm⟩
  algebraMap_mem' t := ⟨C (algebraMap _ _ t), fun q => by rw [eval₂_C]; rfl⟩
variable {S}
theorem w740666 : (fun q => q.2) ∈ w238084 S := ⟨X, fun _ => (eval₂_X _ _).symm⟩
theorem w814007 {f : Y → ℂ} (a : AnalyticOnNhd ℂ f S) : (fun q => f q.1) ∈ w238084 S := ⟨C ⟨f, a⟩, fun q => by rw [eval₂_C]; rfl⟩
theorem w580732 {O : Type} [Fintype O] {d : ℕ} {g : Y → O × Fin d → ℂ} {y} (a : AnalyticAt ℂ g y) (k : Fin d → ℕ) (w : ℂ) :
    AnalyticAt ℂ (fun (q : Y × ℂ) o => ∑ i, g q.1 (o, i) * q.2 ^ k i) (y, w) := .pi fun o => Finset.analyticAt_fun_sum _ fun i _ =>
  ((analyticAt_pi_iff.1 a (o, i)).comp_of_eq analyticAt_fst rfl).mul (analyticAt_snd.pow _)
theorem rep {O : Type} [Fintype O] [Nonempty O] {f : Y × ℂ → O → ℂ} (h : ∀ o, (f · o) ∈ w238084 S) : ∃ (d : ℕ) (g : Y → O × Fin (d + 1) → ℂ),
    AnalyticOnNhd ℂ g S ∧ (∀ q, f q = fun o => ∑ i, g q.1 (o, i) * q.2 ^ (i : ℕ)) ∧ (d = 0 ∨ ∃ o y, g y (o, Fin.last d) ≠ 0) := by
  choose Q hQ using h
  obtain ⟨o, -, m⟩ := Finset.univ.exists_max_image (fun o => (Q o).natDegree) Finset.univ_nonempty
  exact ⟨(Q o).natDegree, fun y p => ((Q p.1).coeff p.2).1 y, fun y u => .pi fun p => ((Q p.1).coeff p.2).2 y u, fun q => funext fun o' =>
    ((hQ o' q).trans (eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (m o' (Finset.mem_univ _))) _)).trans (Finset.sum_range _),
    or_iff_not_imp_left.2 fun n => ⟨o, Function.ne_iff.1 fun e => leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero n))
      (Subtype.ext e)⟩⟩
end

theorem w371773 {f : (Fin N → ℂ) × ℂ → Option ι → ℂ} (h : ∀ o, (f · o) ∈ w238084 univ) (b : ∀ v ∈ K.Ω, ∀ τ : ℂ, τ.im = 1 → w161820 K (f (v, τ)))
    {v₀} (m : v₀ ∈ K.Ω) (h₀ : ∀ τ : ℂ, 1 ≤ τ.im → w161820 K (f (v₀, τ))) : ∀ v ∈ K.Ω, ∀ τ : ℂ, 1 < τ.im → w161820 K (f (v, τ)) := by
  obtain ⟨d, g, a, e, l⟩ := rep h
  obtain ⟨F, a', e', l'⟩ : ∃ F : (Fin N → ℂ) × ℂ → Option ι → ℂ, (∀ q, AnalyticAt ℂ F q) ∧ (∀ v u, u ≠ 0 → (w161820 K (F (v, u)) ↔ w161820 K (f (v, u⁻¹)))) ∧
      ∃ v ∈ K.Ω, F (v, 0) ≠ 0 := by
    refine ⟨_, fun q => w580732 (a q.1 trivial) (fun i => d - i) q.2, fun v u n => Iff.trans (iff_of_eq (congrArg _ (funext fun o => ?_)))
      (w036724 (pow_ne_zero d n)), by_contra fun n => ?_⟩
    · simp only [e, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_sub₀ _ n (Nat.lt_succ_iff.1 i.2), inv_pow, mul_left_comm]
    have z : ∀ o, ∀ v ∈ K.Ω, g v (o, Fin.last d) = 0 := fun o v u => by
      have := congrFun (not_not.1 fun k => n ⟨v, u, k⟩) o
      rwa [Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (zero_pow (Nat.sub_ne_zero_of_lt i.2)), zero_add,
        Fin.val_last, Nat.sub_self, pow_zero, mul_one] at this
    rcases l with rfl | ⟨o, y, l⟩
    · exact (h₀ I le_rfl).1 ((congrFun (e _) _).trans ((Fin.sum_univ_one _).trans (mul_eq_zero_of_left (z none v₀ m) _)))
    · exact l (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun y u => analyticAt_pi_iff.1 (a y u) _)
        isPreconnected_univ trivial (mem_of_superset (K.op.1.mem_nhds m) (z o)) trivial)
  have k : ∀ u : ℂ, u ≠ 0 → ∃ t : ℝ, 0 < t ∧ dist u (-I / 2) - 1 / 2 = t * (1 - u⁻¹.im) := fun u n => by
    have n0 := normSq_pos.2 n
    refine ⟨normSq u / (dist u (-I / 2) + 1 / 2), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm, ← sq_sub_sq, dist_eq_norm, Complex.sq_norm, inv_im, mul_sub,
      mul_div_cancel₀ _ n0.ne']
    simp [normSq_apply]; ring
  let T := sphere (-I / 2) (1 / 2) \ {0}
  have t0 : (0 : ℂ) ∈ closure T := mem_closure_of_tendsto (f := fun t : ℝ => ((t : ℂ) + I)⁻¹) (b := atTop)
    (tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono (fun t => by
      simpa using re_le_norm (t + I)) tendsto_id))) (.of_forall fun t =>
      have n : ((t : ℂ) + I)⁻¹ ≠ 0 := inv_ne_zero fun z => by simpa using congrArg im z
      ⟨(k _ n).elim fun _ w => sub_eq_zero.1 (w.2.trans (by simp)), n⟩)
  have t1 : ∀ v ∈ K.Ω, ∀ u ∈ T, w161820 K (F (v, u)) := fun v w u x => (e' v u x.2).2 (b v w _ ((k u x.2).elim fun _ y =>
    (sub_eq_zero.1 ((mul_eq_zero.1 (y.2.symm.trans (sub_eq_zero.2 x.1))).resolve_left y.1.ne')).symm))
  have z : ∀ v ∈ K.Ω, F (v, 0) none ≠ 0 := fun v w => by
    obtain ⟨v₁, w₁, n⟩ := l'
    obtain ⟨C, -, hC⟩ := w668094 K
    have c : ∀ u s, AnalyticAt ℂ (fun q : ℂ × ℂ => F (v + q.2 • (v₁ - v), q.1) none) (u, s) := fun u s => (analyticAt_pi_iff.1 (a' _) none).comp
      ((analyticAt_const.add (analyticAt_snd.smul analyticAt_const)).prod analyticAt_fst)
    have c' := fun u s => (c u s).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have cF := ((a' (v₁, 0)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).continuousAt
    obtain ⟨r, w575353, hr⟩ := nhds_basis_closedBall.eventually_iff.1 ((eventually_nhdsWithin_iff.1
      ((c' 0 0).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun x => n (norm_le_zero_iff.1 ((ContinuousWithinAt.closure_le t0
        cF.norm.continuousWithinAt (continuousAt_const.mul (continuousAt_pi.1 cF none).norm).continuousWithinAt
        fun u y => hC _ (t1 v₁ w₁ u y)).trans_eq (mul_eq_zero_of_right _ (norm_eq_zero.2 (by
          simpa using AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun s _ => c' 0 s) isPreconnected_univ trivial x
            (mem_univ 1)))))))).and (((continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : ℂ) v
      (by simp : v + (0 : ℂ) • (v₁ - v) = v)).eventually (K.op.1.mem_nhds w)))
    simpa using w005232 (r := fun u s => F (v + s • (v₁ - v), u) none) (w₀ := 0) w575353 (fun u s _ => ⟨(c u s).continuousAt, (c' u s).differentiableAt⟩)
      (fun s y => (hr (sphere_subset_closedBall y)).1 (ne_of_mem_sphere y w575353.ne')) ((mem_closure_iff_frequently.1 t0).mono
        fun u y s x => (t1 _ (hr x).2 u y).1) 0 (mem_closedBall_self w575353.le)
  intro v w τ hτ
  have n : τ⁻¹ ≠ 0 := inv_ne_zero fun z => by norm_num [z] at hτ
  rw [← inv_inv τ] at hτ ⊢
  refine (e' v _ n).1 (w566004 K.op.2.1.isPreconnected one_half_pos (fun q _ => a' q) (T := T) diff_subset
    (fun u y => (em (u = 0)).elim (fun x => x ▸ t0) fun x => subset_closure ⟨y, x⟩) (fun v w => ⟨fun u y => (em (u = 0)).elim
      (fun x => x ▸ z v w) fun x => (t1 v w u ⟨y, x⟩).1, t1 v w⟩) m (fun u y => (em (u = 0)).elim (fun x => x ▸ z v₀ m) fun x =>
        ((e' v₀ u x).2 (h₀ _ ((k u x).elim fun _ j => sub_nonpos.1 (nonpos_of_mul_nonpos_right (j.2.ge.trans (sub_nonpos.2 y)) j.1)))).1)
    v w _ ((k _ n).elim fun _ j => sub_neg.1 (j.2.trans_lt (mul_neg_of_pos_of_neg j.1 (sub_neg.2 hτ)))))

def w391041 : Set ℂ := {z | -(3 / 4) < z.im}
def w808137 : Set ℂ := ball 0 (Real.exp (-2 * π * -(3 / 4) / 1))
theorem w451526 {z : ℂ} : qParam 1 z ∈ w808137 ↔ z ∈ w391041 := mem_ball_zero_iff.trans (norm_qParam_lt_iff one_pos _ z)
theorem w069986 {x : ℂ} (h : x ∈ w808137) (n : x ≠ 0) : ∃ z ∈ w391041, qParam 1 z = x :=
  ⟨_, w451526.1 ((qParam_right_inv one_ne_zero n).symm ▸ h), qParam_right_inv one_ne_zero n⟩
theorem w213170 {z w : ℂ} : ‖qParam 1 z‖ ≤ ‖qParam 1 w‖ ↔ w.im ≤ z.im :=
  le_iff_le_iff_lt_iff_lt.2 (by rw [norm_qParam 1 z]; exact norm_qParam_lt_iff one_pos _ w)
theorem w013419 {f : ℂ → ℂ} {C : ℝ} (d : ∀ u ∈ w391041, DifferentiableAt ℂ f u) (p : ∀ u ∈ w391041, f (u + 1) = f u)
    (b : ∀ u : ℂ, 0 < u.im → ‖f u‖ ≤ C) : ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F w808137 ∧ ∀ u ∈ w391041, F (qParam 1 u) = f u := by
  have w855738 : Function.Periodic (w391041.indicator f) (1 : ℝ) := fun u => by
    have e : u + 1 ∈ w391041 ↔ u ∈ w391041 := by simp [w391041]
    rw [ofReal_one]
    by_cases h : u ∈ w391041
    · rw [indicator_of_mem h, indicator_of_mem (e.2 h), p u h]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt e.1 h)]
  have d' : ∀ u ∈ w391041, DifferentiableAt ℂ (w391041.indicator f) u := fun u h => (d u h).congr_of_eventuallyEq
    (((isOpen_lt continuous_const continuous_im).eventually_mem h).mono fun _ h => indicator_of_mem h f)
  have ev : ∀ᶠ z in comap im atTop, 0 < z.im ∧ z ∈ w391041 := (show ∀ᶠ z in comap im atTop, 0 < z.im from
    preimage_mem_comap (Ioi_mem_atTop 0)).mono fun z h => ⟨h, lt_trans (by norm_num) h⟩
  refine ⟨cuspFunction 1 (w391041.indicator f), DifferentiableOn.analyticOnNhd (fun q h => DifferentiableAt.differentiableWithinAt ?_) isOpen_ball,
    fun u h => (eq_cuspFunction one_ne_zero w855738 u).trans (indicator_of_mem h f)⟩
  by_cases h0 : q = 0
  · exact h0 ▸ differentiableAt_cuspFunction_zero one_pos w855738 (ev.mono fun z h => d' z h.2) (Asymptotics.IsBigO.of_bound C (ev.mono fun z h => by
      rw [indicator_of_mem h.2, Pi.one_apply, norm_one, mul_one]; exact b z h.1))
  · obtain ⟨u, hu, rfl⟩ := w069986 h h0
    exact differentiableAt_cuspFunction one_ne_zero w855738 (d' u hu)

theorem w941717 {f : ℂ × ℂ → Option ι → ℂ} (h : ∀ o, (f · o) ∈ w238084 w808137) (b : ∀ z ∈ w391041, ∀ w : ℂ, w.im = z.im → w161820 K (f (qParam 1 z, w))) :
    ∃ F : ℂ × ℂ → Option ι → ℂ, (∀ x ∈ w808137, ∀ w, AnalyticAt ℂ F (x, w) ∧ (x ≠ 0 → ∃ t : ℂ, t ≠ 0 ∧ F (x, w) = t • f (x, w))) ∧
      ∀ w ∈ w391041, ∀ x, ‖x‖ < ‖qParam 1 w‖ → w161820 K (F (x, w)) := by
  classical
  obtain ⟨d, g₀, a₀, e₀, -⟩ := rep h
  have m0 : (0 : ℂ) ∈ w808137 := mem_ball_self (Real.exp_pos _)
  have h0 : (0 : ℂ) ∈ w391041 := by norm_num [w391041]
  obtain ⟨k, g₁, a₁, n₁, e₁⟩ := (a₀ 0 m0).exists_eventuallyEq_pow_smul_nonzero_iff.2 fun z => (b 0 h0 0 rfl).1 (by
    simp [e₀, a₀.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected m0 z (w451526.2 h0)])
  obtain ⟨g, a, n, e⟩ : ∃ g : ℂ → _, AnalyticOnNhd ℂ g w808137 ∧ g 0 ≠ 0 ∧ ∀ x, x ≠ 0 → g x = (x ^ k)⁻¹ • g₀ x := by
    refine ⟨fun x => if x = 0 then g₁ 0 else (x ^ k)⁻¹ • g₀ x, fun x u => ?_, (if_pos rfl).trans_ne n₁, fun x u => if_neg u⟩
    by_cases c : x = 0
    · subst c
      refine a₁.congr (e₁.mono fun y v => ?_)
      by_cases c : y = 0
      exacts [((if_pos c).trans (congrArg g₁ c.symm)).symm, ((if_neg c).trans (by rw [v, sub_zero, inv_smul_smul₀ (pow_ne_zero k c)])).symm]
    · exact (((analyticAt_id.pow k).inv (pow_ne_zero k c)).smul (a₀ x u)).congr ((eventually_ne_nhds c).mono fun y v => (if_neg v).symm)
  obtain ⟨F, w772004⟩ : ∃ F : ℂ × ℂ → Option ι → ℂ, F = fun q o => ∑ i, g q.1 (o, i) * q.2 ^ (i : ℕ) := ⟨_, rfl⟩
  have w020604 : ∀ x ∈ w808137, ∀ w, AnalyticAt ℂ F (x, w) := fun x u w => w772004 ▸ w580732 (a x u) _ w
  have sF : ∀ x w, x ≠ 0 → F (x, w) = (x ^ k)⁻¹ • f (x, w) := fun x w u => funext fun o => by
    simp only [w772004, e₀, e x u, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have q0 : ∀ w, qParam 1 w ≠ 0 := fun w => exp_ne_zero _
  have w734432 : ∀ w ∈ w391041, ∀ s ∈ closedBall (0 : ℂ) 1, ‖qParam 1 w * s‖ ≤ ‖qParam 1 w‖ ∧ qParam 1 w * s ∈ w808137 := fun w u s v =>
    have := (norm_mul (qParam 1 w) s).trans_le (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.1 v))
    ⟨this, mem_ball_zero_iff.2 (this.trans_lt (mem_ball_zero_iff.1 (w451526.2 u)))⟩
  have c : ∀ w ∈ w391041, ∀ s ∈ sphere (0 : ℂ) 1, w161820 K (F (qParam 1 w * s, w)) := fun w u s v => by
    have n := mul_ne_zero (q0 w) (ne_of_mem_sphere v one_ne_zero)
    obtain ⟨z, hz, w337609⟩ := w069986 (w734432 w u s (sphere_subset_closedBall v)).2 n
    have : ‖qParam 1 z‖ = ‖qParam 1 w‖ := by rw [w337609, norm_mul, mem_sphere_zero_iff_norm.1 v, mul_one]
    rw [sF _ _ n, w036724 (inv_ne_zero (pow_ne_zero k n)), ← w337609]
    exact b z hz w ((w213170.1 this.le).antisymm (w213170.1 this.ge))
  obtain ⟨w₀, m, h₀⟩ : ∃ w ∈ w391041, ∀ s ∈ closedBall (0 : ℂ) 1, F (qParam 1 w * s, w) none ≠ 0 := by
    obtain ⟨C, C0, hC⟩ := w668094 K
    obtain ⟨⟨o, j⟩, w887069⟩ := Function.ne_iff.1 n
    obtain ⟨δ, δ0, hδ⟩ : ∃ δ > (0 : ℝ), ∀ᶠ t : ℝ in atTop, δ ≤ ‖F (0, t * I) o‖ := by
      obtain ⟨P, p0, w188036⟩ : ∃ P : Polynomial ℂ, P ≠ 0 ∧ ∀ w, F (0, w) o = P.eval w := ⟨∑ i : Fin (d + 1), monomial i (g 0 (o, i)), fun z => w887069 (by
        simpa [coeff_monomial, Fin.val_inj] using congrArg (·.coeff j) z), fun w => by simp [w772004, eval_finset_sum]⟩
      simp only [w188036]
      by_cases c : 0 < P.degree
      · exact ⟨1, one_pos, (P.tendsto_norm_atTop c (tendsto_abs_atTop_atTop.congr fun t => by simp)).eventually_ge_atTop 1⟩
      · rw [eq_C_of_degree_le_zero (not_lt.1 c)] at p0 ⊢
        exact ⟨_, norm_pos_iff.2 (C_ne_zero.1 p0), .of_forall fun t => by rw [eval_C]⟩
    obtain ⟨L, w763331, hL⟩ := (a 0 m0).differentiableAt.isBigO_sub.exists_pos
    obtain ⟨r, w575353, hr⟩ := nhds_basis_closedBall.eventually_iff.1 hL.bound
    obtain ⟨t, t1, t2, w823203, w748634⟩ := ((eventually_ge_atTop 1).and (hδ.and ((Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const w575353).and
      (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).const_mul ((2 * C + 1) * ((d + 1) * L))).eventually_lt_const
        ((mul_zero _).trans_lt δ0))))).exists
    have m : (t : ℂ) * I ∈ w391041 := by simp only [w391041, mem_setOf_eq, mul_I_im, ofReal_re]; linarith
    have l : ∀ s ∈ closedBall (0 : ℂ) 1, ∀ o, ‖F (qParam 1 (t * I) * s, t * I) o - F (0, t * I) o‖ ≤
        (d + 1) * L * (t ^ d * Real.exp (-t)) := fun s v o => by
      have w702372 : ‖qParam 1 (t * I) * s‖ ≤ Real.exp (-t) := (w734432 _ m s v).1.trans ((norm_qParam _ _).trans_le (Real.exp_le_exp.2 (by
        simp only [mul_I_im, ofReal_re, div_one]; nlinarith [Real.two_le_pi])))
      have l1 := (hr (mem_closedBall_zero_iff.2 (w702372.trans w823203))).trans (mul_le_mul_of_nonneg_left (((congrArg norm (sub_zero _))).trans_le w702372) w763331.le)
      simp only [w772004, ← Finset.sum_sub_distrib, ← sub_mul]
      refine (norm_sum_le_of_le _ fun i _ => (norm_mul _ _).trans_le (mul_le_mul ((norm_le_pi_norm (_ - g 0) (o, i)).trans l1)
        (show _ ≤ t ^ d by
          rw [norm_pow, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]; exact pow_le_pow_right₀ t1 (Nat.lt_succ_iff.1 i.2))
        (norm_nonneg _) (by positivity))).trans_eq ?_
      simp; ring
    refine ⟨_, m, fun s v z => ?_⟩
    have s1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have u1 := l 1 (sphere_subset_closedBall s1)
    have w780697 := l s v none
    have w991243 := (norm_le_pi_norm _ o).trans (hC _ (c _ m 1 s1))
    rw [z, zero_sub, norm_neg] at w780697
    have u4 := mul_le_mul_of_nonneg_left ((norm_le_insert' _ _).trans (add_le_add w780697 (u1 none))) C0.le
    have w801816 := (norm_le_insert _ _).trans (add_le_add_right (u1 o) _)
    nlinarith
  refine ⟨F, fun x u w => ⟨w020604 x u w, fun v => ⟨_, inv_ne_zero (pow_ne_zero k v), sF x w v⟩⟩, fun w u x v => ?_⟩
  rw [← mul_div_cancel₀ x (q0 w)]
  exact w566004 (f := fun p => F (qParam 1 p.1 * p.2, p.1)) (convex_halfSpace_im_gt _).isPreconnected one_pos (fun p y =>
    (w020604 _ (w734432 _ y.1 _ y.2).2 _).comp_of_eq (((((differentiable_qParam.analyticAt _).comp analyticAt_fst).mul analyticAt_snd).prod analyticAt_fst)) rfl)
    subset_rfl subset_closure (fun w u => ⟨fun s v => (c w u s v).1, c w u⟩) m h₀ w u _
    (mem_ball_zero_iff.2 ((norm_div _ _).trans_lt ((div_lt_one (norm_pos_iff.2 (q0 w))).2 v)))
end w399838.v999912.w839784
