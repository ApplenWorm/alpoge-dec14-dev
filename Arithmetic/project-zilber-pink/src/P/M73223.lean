import P.M71375
import P.M06464
import P.M04543
import P.M58449
import P.M77963

set_option autoImplicit false
noncomputable section
namespace w399838.w276988.w304435
open w581521 w581521.Z w581521.Z.v080436 Matrix Filter Topology Metric
open w810138.F (v343061)
open w581521.v783488 (w122178)
open w581521.w964983 (w379299)
section
variable {N : ℕ} {p : (Fin N → ℂ) → Fin N → ℂ} {v₀ : Fin N → ℂ} {ρ : ℝ}
theorem v383748 (a : AnalyticAt ℂ p v₀) (i : Function.Injective (fderiv ℂ p v₀)) :
    ∃ T : (Fin N → ℂ) ≃L[ℂ] Fin N → ℂ, HasStrictFDerivAt p (T : (Fin N → ℂ) →L[ℂ] Fin N → ℂ) v₀ :=
  ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℂ p v₀).toLinearMap i).toContinuousLinearEquiv,
    a.hasStrictFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)⟩
theorem lift {O K : Set (Fin N → ℂ)} (o : IsOpen O) (w464246 : ∀ v ∈ O, AnalyticAt ℂ p v ∧ Function.Injective (fderiv ℂ p v))
    (k : IsCompact K) (w450805 : K ⊆ O) (h : ∀ v ∈ O, p v ∈ ball (p v₀) ρ →
      ∃ g, ContinuousOn g O ∧ (∀ v ∈ O, g v ∈ O ∧ p (g v) = p v) ∧ ∃ x ∈ K, v = g x) (m : v₀ ∈ O) (r : 0 < ρ) :
    ∃ σ, DifferentiableOn ℂ σ (ball (p v₀) ρ) ∧ σ (p v₀) = v₀ ∧ ∀ w ∈ ball (p v₀) ρ, σ w ∈ O ∧ p (σ w) = w := by
  classical
  have c := w632733.w857014 O _ (p ∘ Subtype.val) (ball (p v₀) ρ) {f | Continuous f ∧ ∀ x, p (f x) = p x}
    (ContinuousOn.restrict fun v a => (w464246 v a).1.continuousAt.continuousWithinAt) isOpen_ball
    (IsLocalHomeomorphOn.comp (t := O) (fun v a => (v383748 (w464246 v a).1 (w464246 v a).2).elim fun T h =>
      ⟨h.toOpenPartialHomeomorph p, h.mem_toOpenPartialHomeomorph_source, rfl⟩)
      o.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn fun x _ => x.2) (fun _ => id)
    fun b hb => ⟨Subtype.val ⁻¹' K, Topology.IsInducing.subtypeVal.isCompact_preimage' k (by simpa using w450805),
      mem_of_superset (isOpen_ball.mem_nhds hb) fun b' hb' x e => by
        obtain ⟨f, f1, f2, y, w223984, y2⟩ := h x x.2 (Set.mem_of_eq_of_mem e hb')
        exact ⟨fun z => ⟨f z, (f2 z z.2).1⟩, ⟨f1.restrict.subtype_mk _, fun z => (f2 z z.2).2⟩, ⟨y, w450805 w223984⟩, w223984, Subtype.ext y2⟩⟩
  have w277002 := mem_ball_self (x := p v₀) r
  have := (convex_ball (p v₀) ρ).contractibleSpace ⟨_, w277002⟩
  have := (isOpen_ball (x := p v₀) (ε := ρ)).locallyPathConnectedSpace
  obtain ⟨L, ⟨w702372, l1⟩, -⟩ := c.existsUnique_continuousMap_lifts (⟨Subtype.val, continuous_subtype_val⟩ : C(ball (p v₀) ρ, _))
    (a₀ := ⟨_, w277002⟩) (e₀ := ⟨v₀, m⟩) rfl fun v => v.2
  obtain ⟨g, hg⟩ : ∃ g : (Fin N → ℂ) → Fin N → ℂ, ∀ v : ball (p v₀) ρ, g v = L v :=
    ⟨fun v => if h : v ∈ ball (p v₀) ρ then L ⟨v, h⟩ else 0, fun v => dif_pos v.2⟩
  have gc : ContinuousOn g (ball (p v₀) ρ) :=
    continuousOn_iff_continuous_restrict.2 ((continuous_subtype_val.comp L.continuous).congr fun v => (hg v).symm)
  have e : ∀ w ∈ ball (p v₀) ρ, g w ∈ O ∧ p (g w) = w := fun w u => by
    rw [hg ⟨w, u⟩]; exact ⟨(L _).2, congrFun l1 ⟨w, u⟩⟩
  refine ⟨g, fun w u => ?_, (hg ⟨_, w277002⟩).trans (congrArg Subtype.val w702372), e⟩
  have n := isOpen_ball.mem_nhds u
  obtain ⟨T, t⟩ := v383748 (w464246 _ (e w u).1).1 (w464246 _ (e w u).1).2
  exact (HasFDerivAt.of_local_left_inverse (gc.continuousAt n) t.hasFDerivAt
    (mem_of_superset n fun x a => (e x a).2)).differentiableAt.differentiableWithinAt
theorem w599211 (L : (Fin N → ℂ) →L[ℂ] Fin N → ℂ) {x : ℝ} (h : ‖L‖ ≤ x) : ‖L.det‖ ≤ N.factorial * x ^ N := by
  have := Matrix.det_le (A := LinearMap.toMatrix' L.toLinearMap) (abv := NormedField.toAbsoluteValue ℂ) (x := x) fun i j =>
    (norm_le_pi_norm (L (Pi.single j 1)) i).trans ((L.le_opNorm _).trans (by rwa [Pi.norm_single, norm_one, mul_one]))
  rwa [LinearMap.det_toMatrix', Fintype.card_fin, nsmul_eq_mul] at this
theorem w004499 {σ : (Fin N → ℂ) → Fin N → ℂ} {β : ℝ} (d : DifferentiableAt ℂ p (σ v₀)) (s : DifferentiableOn ℂ σ (ball v₀ ρ)) (r : 0 < ρ)
    (e : ∀ w ∈ ball v₀ ρ, ‖σ w‖ ≤ β ∧ p (σ w) = w) : 1 ≤ ‖(fderiv ℂ p (σ v₀)).det‖ * (N.factorial * (2 * β / ρ) ^ N) := by
  have n := ball_mem_nhds v₀ r
  have k : fderiv ℂ p (σ v₀) ∘L fderiv ℂ σ v₀ = .id ℂ _ := (d.hasFDerivAt.comp v₀ (s.differentiableAt n).hasFDerivAt).unique
    ((hasFDerivAt_id v₀).congr_of_eventuallyEq (mem_of_superset n fun w u => (e w u).2))
  have q : (fderiv ℂ p (σ v₀)).det * (fderiv ℂ σ v₀).det = 1 :=
    (LinearMap.det_comp _ _).symm.trans ((congrArg ContinuousLinearMap.det k).trans LinearMap.det_id)
  refine (norm_one (α := ℂ)).ge.trans (q ▸ norm_mul_le_of_le le_rfl (w599211 _ (Complex.norm_fderiv_le_div_of_mapsTo_ball s (fun w u => ?_) r)))
  rw [mem_closedBall_iff_norm, two_mul]
  exact norm_sub_le_of_le (e w u).1 (e _ (mem_ball_self r)).1
theorem inj {q : (Fin N → ℂ) → Fin N → ℂ} {s : ℝ} (d : DifferentiableAt ℂ p v₀) (d' : DifferentiableAt ℂ q v₀)
    (i : Function.Injective (fderiv ℂ q v₀)) (h : ∀ᶠ v in 𝓝 v₀, ‖q v - q v₀‖ ≤ s * ‖p v - p v₀‖) : Function.Injective (fderiv ℂ p v₀) := by
  refine (injective_iff_map_eq_zero _).2 fun ξ e => (injective_iff_map_eq_zero _).1 i ξ (norm_le_zero_iff.1 ?_)
  have t : Tendsto (fun t : ℂ => v₀ + t • ξ) (𝓝[≠] 0) (𝓝 v₀) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto_of_tendsto (d'.hasFDerivAt.hasLineDerivAt ξ).tendsto_slope_zero.norm
    ((d.hasFDerivAt.hasLineDerivAt ξ).tendsto_slope_zero.norm.const_mul s) ((t.eventually h).mono fun x a => by
      simp only [norm_smul]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left a (norm_nonneg _))
  rwa [e, norm_zero, mul_zero] at this
end
theorem w080373 {σ κ : Type} [Fintype σ] [Fintype κ] (u v : κ → ℂ) (I : σ → κ) : ‖u ∘ I - v ∘ I‖ ≤ ‖u - v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => norm_le_pi_norm (u - v) (I a)
def w284578 {κ : Type} (V : (κ → ℂ) → Prop) (T : Finset κ) (N : ℕ) (p : ℝ × ℝ) : Prop :=
  ∀ u, V u → (∀ i, ‖u i‖ ≤ 1) → (∀ i ∈ T, ∀ η : ℝ, ‖u i‖ ≤ η → 1 ≤ p.1 * η) → ∃ I : Fin N → κ, ∀ v v' (δ ε : ℝ), V v → V v' →
    p.2 * δ ≤ 1 → (∀ i, ‖v i - u i‖ ≤ δ) → (∀ i, ‖v' i - u i‖ ≤ δ) → 0 ≤ ε → (∀ a, ‖v (I a) - v' (I a)‖ ≤ ε) → ∀ i, ‖v i - v' i‖ ≤ p.2 * ε
set_option synthInstance.maxSize 20000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem w654606 (w296653 : K.w388819) {R r N : ℕ} (b : w524132 R) (l : r ≤ R) {S : (Fin r → ℂ) × (Fin r → ℂ) → Prop} (h : w671894 R S) (i₀ : Fin r) (T : Finset (Fin r)) :
    w580425 (A 40 R) (w284578 (fun u => u i₀ = 1 ∧ S (u, u)) T N) := by
  have := w296653.w975141 b
  have : K.w219439 (K.w975141 b) r 0 := ⟨l⟩
  have h1 := (K.w673381.v376620 (s := K.w975141 b) h).v054026.comp
  have h2 : w580425 ((K.w975141 b).v836415 9) fun u : Fin r → ℂ => u i₀ = 1 ∧ S (u, u) := K.w402775 (K.w975141 b) 9
  generalize (fun u : Fin r → ℂ => u i₀ = 1 ∧ S (u, u)) = V at h2 ⊢
  replace h1 := (K.w673381.v376620 (s := K.w975141 b) h2).comp
  unfold w284578
  exact K.w946645 (K.w975141 b) 40

variable {D : w063846} {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {i₀ : κ} {y : w295602 D.n ℝ} {T : Finset κ} {u : κ → ℂ}
variable (θ i₀) in
def w143419 (u : κ → ℂ) : Prop := ∃ x ∈ D.X, θ x i₀ ≠ 0 ∧ v343061 θ i₀ x = u
theorem w962180 (n : θ y i₀ ≠ 0) : ‖θ y - θ y i₀ • u‖ = ‖v343061 θ i₀ y - u‖ * ‖θ y i₀‖ := by
  rw [mul_comm, ← norm_smul, smul_sub]
  exact congrArg (‖· - _‖) (funext fun b => (mul_div_cancel₀ _ n).symm)
variable (c : w122178 D) (h : D.Base 3 θ 𝒯) (hA : ∀ k, AnalyticOnNhd ℂ (fun v => θ (c.pt v) k) c.Ω)
include hA in
theorem w464246 {σ : Type} [Fintype σ] (I : σ → κ) {v} (m : v ∈ c.Ω) (n : θ (c.pt v) i₀ ≠ 0) : AnalyticAt ℂ (fun v => v343061 θ i₀ (c.pt v) ∘ I) v :=
  analyticAt_pi_iff.2 fun _ => (hA _ v m).div (hA _ v m) n
include h
include c in
theorem w749805 (hT : T ∈ 𝒯) (C : ℝ) : ∃ b : ℝ, ∀ y ∈ D.X, (∀ k ∈ T, ‖θ y‖ ≤ C * ‖θ y k‖) → ∃ γ ∈ D.w499190 3, ‖v089970 γ y‖ ≤ b := by
  obtain ⟨𝒞, fin, w511153, low⟩ := h.low
  choose! b hb using fun a ha => (low a ha).elim fun Θ x => v783488.w897563 (θ := θ) c three_pos hT subset_rfl C x.1 x.2
  obtain ⟨b₀, w747348⟩ := (fin.image b).bddAbove
  refine ⟨b₀, fun y m e => ?_⟩
  obtain ⟨γ, g, s, s1, s2⟩ := w511153 _ m
  exact ⟨γ, g, (hb s s1 _ s2 fun k w => (v783488.w042032 (w031811 h g m)).2 (e k w)).trans (w747348 ⟨s, s1, rfl⟩)⟩
include hA
theorem v807956 (w620623 : w496632) (m : w143419 θ i₀ u) : ∃ (I : Fin c.N → κ) (L : ℝ), ∃ W ∈ 𝓝 u, 0 ≤ L ∧ ∀ v ∈ W, ∀ v' ∈ W, w143419 θ i₀ v → w143419 θ i₀ v' →
    ‖v - v'‖ ≤ L * ‖v ∘ I - v' ∘ I‖ := by
  obtain ⟨y, m, n, rfl⟩ := m
  obtain ⟨v, w573381, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y := ⟨_, (c.bij.2 y m).1, (c.bij.2 y m).2.1⟩
  obtain ⟨ψ, a1, a2, a3⟩ := w620623 D 3 κ θ 𝒯 three_pos dvd_rfl h c i₀ v w573381 n
  obtain ⟨I, hI⟩ := v783488.w667821 h hA w573381 n
  obtain ⟨E, t⟩ := v383748 (w464246 c hA I w573381 n) hI
  have g := (w464246 c hA id w573381 n).hasStrictFDerivAt
  rw [← t.localInverse_apply_image] at g
  obtain ⟨L, W, w247127, w187560⟩ := (g.comp _ t.to_localInverse).exists_lipschitzOnWith
  have t1 : Tendsto ψ (𝓝 (v343061 θ i₀ (c.pt v))) (𝓝 v) := by simpa only [a2.self_of_nhds] using a1.continuousAt.tendsto
  have t2 : Tendsto (fun u : κ → ℂ => u ∘ I) (𝓝 (v343061 θ i₀ (c.pt v))) (𝓝 _) := (continuous_pi fun a => continuous_apply (I a)).tendsto _
  refine ⟨I, L, _, (t2.eventually w247127).and (a3.and (t1.eventually t.eventually_left_inverse)), L.2, fun x a x' a' b b' => ?_⟩
  have k := w187560.norm_sub_le a.1 a'.1
  have e := a.2.2
  have e' := a'.2.2
  rw [a.2.1 b] at e
  rw [a'.2.1 b'] at e'
  simp only [e, e', a.2.1 b, a'.2.1 b'] at k
  exact k
theorem w267333 (w620623 : w496632) (hT : T ∈ 𝒯) (τ : ℝ) : ∀ᶠ s in atTop, w284578 (w143419 θ i₀) T c.N (τ, s) := by
  refine mem_iff_ultrafilter.2 fun 𝒰 le => by_contra fun n => ?_
  have k := Ultrafilter.eventually_not.2 n
  simp only [w284578, not_forall, w143419, Set.mem_setOf_eq] at k
  obtain ⟨z, hz⟩ := (k.mono fun s ⟨_, ⟨x, a, b, e⟩, f, g, q⟩ => (⟨x, ⟨a, b⟩, e ▸ f, e ▸ g, e ▸ q⟩ :
    ∃ x, (x ∈ D.X ∧ θ x i₀ ≠ 0) ∧ (∀ i, ‖v343061 θ i₀ x i‖ ≤ 1) ∧ (∀ i ∈ T, ∀ η : ℝ, ‖v343061 θ i₀ x i‖ ≤ η → 1 ≤ τ * η) ∧ ¬ ∃ I : Fin c.N → κ,
      ∀ v v' (δ ε : ℝ), w143419 θ i₀ v → w143419 θ i₀ v' → s * δ ≤ 1 → (∀ i, ‖v i - v343061 θ i₀ x i‖ ≤ δ) → (∀ i, ‖v' i - v343061 θ i₀ x i‖ ≤ δ) → 0 ≤ ε →
        (∀ a, ‖v (I a) - v' (I a)‖ ≤ ε) → ∀ i, ‖v i - v' i‖ ≤ s * ε)).choice
  obtain ⟨u, -, t⟩ := (isCompact_closedBall (0 : κ → ℂ) 1).ultrafilter_le_nhds (𝒰.map fun s => v343061 θ i₀ (z s))
    (le_principal_iff.2 (hz.mono fun _ a => mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 a.2.1)))
  replace t : Tendsto (fun s => v343061 θ i₀ (z s)) 𝒰 (𝓝 u) := t
  obtain ⟨-, y, w223984, -, -, y2⟩ := w860588 c h three_pos 𝒰 (hz.mono fun _ a => a.1) t hT (Finset.prod_ne_zero_iff.2 fun k a e => by
    have := ge_of_tendsto ((tendsto_pi_nhds.1 t k).norm.const_mul τ) (hz.mono fun _ q => q.2.2.1 k a _ le_rfl)
    rw [e, norm_zero, mul_zero] at this
    exact not_lt.2 this one_pos)
  obtain ⟨I, L, W, w247127, w763331, w187560⟩ := v807956 c h hA w620623 ⟨y, w223984, y2⟩
  obtain ⟨r, w575353, w850106⟩ := Metric.mem_nhds_iff.1 w247127
  obtain ⟨s, a, s1, s2, w624511⟩ := (hz.and ((t.eventually (ball_mem_nhds u (half_pos w575353))).and
    (le ((eventually_ge_atTop L).and (eventually_ge_atTop (2 / r)))))).exists
  refine a.2.2.2 ⟨I, fun v v' δ ε b b' d e e' ε0 f i => ?_⟩
  have w : ∀ v : κ → ℂ, (∀ i, ‖v i - v343061 θ i₀ (z s) i‖ ≤ δ) → v ∈ W := fun v e => w850106 (by
    have d0 : 0 ≤ δ := (norm_nonneg _).trans (e i)
    have d1 : dist v (v343061 θ i₀ (z s)) ≤ δ := (dist_eq_norm _ _).trans_le ((pi_norm_le_iff_of_nonneg d0).2 e)
    have d2 := (mul_le_mul_of_nonneg_right w624511 d0).trans d
    rw [div_mul_eq_mul_div, div_le_one w575353] at d2
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt d1 s1).trans_le (by linarith)))
  exact (norm_le_pi_norm (v - v') i).trans ((w187560 v (w v e) v' (w v' e') b b').trans
    (mul_le_mul s2 ((pi_norm_le_iff_of_nonneg ε0).2 f) (norm_nonneg _) (w763331.trans s2)))
theorem v762676 (hT : T ∈ 𝒯) (m : y ∈ D.X) (n : θ y i₀ ≠ 0) {I : Fin c.N → κ} {s : ℝ} (s0 : 0 < s) (u1 : ∀ k ∈ T, s⁻¹ ≤ ‖v343061 θ i₀ y k‖)
    (w994276 : ∀ v v', w143419 θ i₀ v → w143419 θ i₀ v' → ‖v - v343061 θ i₀ y‖ ≤ s⁻¹ → ‖v' - v343061 θ i₀ y‖ ≤ s⁻¹ → ‖v - v'‖ ≤ s * ‖v ∘ I - v' ∘ I‖) :
    ∃ σ, DifferentiableOn ℂ σ (ball (v343061 θ i₀ y ∘ I) (s⁻¹ * (s⁻¹ / 2))) ∧ σ (v343061 θ i₀ y ∘ I) = c.cd y ∧
      ∀ w ∈ ball (v343061 θ i₀ y ∘ I) (s⁻¹ * (s⁻¹ / 2)), σ w ∈ c.Ω ∧ v343061 θ i₀ (c.pt (σ w)) ∘ I = w := by
  have d0 := inv_pos.2 s0
  have w542239 : w143419 θ i₀ (v343061 θ i₀ y) := ⟨y, m, n, rfl⟩
  have w012213 : v343061 θ i₀ (c.pt (c.cd y)) = v343061 θ i₀ y := by rw [(c.bij.2 y m).2.1]
  generalize v343061 θ i₀ y = u at *
  let O := {v ∈ c.Ω | θ (c.pt v) i₀ ≠ 0 ∧ ‖v343061 θ i₀ (c.pt v) - u‖ < s⁻¹}
  have o : IsOpen O := isOpen_iff_mem_nhds.2 fun v a => Eventually.and (c.op.1.mem_nhds a.1) (((hA i₀ v a.1).continuousAt.eventually_ne a.2.1).and
    (((w464246 c hA id a.1 a.2.1).continuousAt.sub continuousAt_const).norm.eventually_lt continuousAt_const a.2.2))
  have io : ∀ v ∈ O, w143419 θ i₀ (v343061 θ i₀ (c.pt v)) := fun v a => ⟨_, (c.bij.1 v a.1).1, a.2.1, rfl⟩
  have w097175 : ∀ x ∈ D.X, θ x i₀ ≠ 0 → ‖v343061 θ i₀ x - u‖ < s⁻¹ → c.cd x ∈ O := fun x a b e =>
    ⟨(c.bij.2 x a).1, (c.bij.2 x a).2.1.symm ▸ ⟨b, e⟩⟩
  obtain ⟨b, hb⟩ := w749805 c h hT ((‖u‖ + s⁻¹ / 2) / (s⁻¹ / 2))
  have k := (isCompact_closedBall (0 : w295602 D.n ℝ) b).inter_right (L.w764984 _ _ _ D.mem).2.2.2.1
  have w130284 := (v046139 c h).mono (Set.inter_subset_right (s := closedBall 0 b))
  obtain ⟨σ, h1, h2, h3⟩ := lift (p := fun v => v343061 θ i₀ (c.pt v) ∘ I) (v₀ := c.cd y) (ρ := s⁻¹ * (s⁻¹ / 2)) o
    (K := c.cd '' {x ∈ closedBall 0 b ∩ D.X | ‖θ x - θ x i₀ • u‖ ≤ s⁻¹ / 2 * ‖θ x i₀‖})
    (fun v a => ⟨w464246 c hA I a.1 a.2.1, (v783488.w667821 h hA a.1 a.2.1).elim fun J w513829 => inj (s := s) (w464246 c hA I a.1 a.2.1).differentiableAt
      (w464246 c hA J a.1 a.2.1).differentiableAt w513829 (mem_of_superset (o.mem_nhds a) fun x e =>
        (w080373 _ _ J).trans (w994276 _ _ (io x e) (io v a) e.2.2.le a.2.2.le))⟩)
    ((k.of_isClosed_subset (k.isClosed.isClosed_le (w130284.sub ((continuousOn_pi.1 w130284 i₀).smul continuousOn_const)).norm
      (continuousOn_const.mul (continuousOn_pi.1 w130284 i₀).norm)) (Set.sep_subset _ _)).image_of_continuousOn (c.w464246.2.mono fun _ a => a.1.2))
    (by
      rintro _ ⟨x, ⟨a, e⟩, rfl⟩
      have z : θ x i₀ ≠ 0 := fun z => h.model.ne x a.2 (by simpa [z] using e)
      rw [w962180 z, mul_le_mul_iff_left₀ (norm_pos_iff.2 z)] at e
      exact w097175 x a.2 z (e.trans_lt (half_lt_self d0)))
    (fun v a e => by
      have x1 := (c.bij.1 v a.1).1
      have q : ‖v343061 θ i₀ (c.pt v) - u‖ ≤ s⁻¹ / 2 := (w994276 _ _ (io v a) w542239 a.2.2.le (by simpa using s0.le)).trans (by
        rw [mem_ball_iff_norm, w012213] at e
        exact (mul_le_mul_of_nonneg_left e.le s0.le).trans_eq (mul_inv_cancel_left₀ s0.ne' _))
      obtain ⟨γ, g, g1⟩ := hb _ x1 fun k w => (v783488.w042032 (x := v343061 θ i₀ (c.pt v))
        ⟨_, a.2.1, funext fun b => (mul_div_cancel₀ _ a.2.1).symm⟩).2 (by
          have a1 := norm_le_insert' (v343061 θ i₀ (c.pt v)) u
          have a2 := norm_le_insert (v343061 θ i₀ (c.pt v) k) (u k)
          have a3 : ‖v343061 θ i₀ (c.pt v) k - u k‖ ≤ _ := norm_le_pi_norm (v343061 θ i₀ (c.pt v) - u) k
          have w560602 := u1 k w
          rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos d0)]
          exact mul_le_mul (by linarith) (by linarith) (half_pos d0).le (by positivity))
      have g2 := w308752 g x1
      have z := (w854379 (w031811 h g x1) i₀).2 a.2.1
      refine ⟨fun v => c.cd (v089970 γ⁻¹ (c.pt v)), c.w464246.2.comp ((continuous_const.matrix_mulVec continuous_id :
        Continuous (v089970 γ⁻¹)).comp_continuousOn (c.w464246.1.continuousOn.mono fun _ a => a.1)) fun v a => w308752 (inv_mem g) (c.bij.1 v a.1).1,
        fun v a => ?_, _, ⟨v089970 γ (c.pt v), ⟨⟨mem_closedBall_zero_iff.2 g1, g2⟩, ?_⟩, rfl⟩, ?_⟩
      · have x1 := (c.bij.1 v a.1).1
        have p := w031811 h (inv_mem g) x1
        exact ⟨w097175 _ (w308752 (inv_mem g) x1) ((w854379 p i₀).2 a.2.1) (w849590 (c₀ := i₀) p ▸ a.2.2), by
          rw [(c.bij.2 _ (w308752 (inv_mem g) x1)).2.1, w849590 p]⟩
      · rw [w962180 z, w849590 (w031811 h g x1)]
        exact mul_le_mul_of_nonneg_right q (norm_nonneg _)
      · simp only [(c.bij.2 _ g2).2.1, ← w964983.P.w963817, inv_mul_cancel, w964983.P.v834731, (c.bij.1 v a.1).2])
    ⟨(c.bij.2 y m).1, (c.bij.2 y m).2.1.symm ▸ n, by simpa [w012213] using s0⟩ (by positivity)
  simp only [w012213] at h1 h2 h3
  exact ⟨σ, h1, h2, fun w a => ⟨(h3 w a).1.1, (h3 w a).2⟩⟩
omit h in
theorem low {t v} (w425014 : w379299 D t) (w573381 : v ∈ c.Ω) (n : θ (t *ᵥ c.pt v) i₀ ≠ 0) {I : Fin c.N → κ} {w₀ : Fin c.N → ℂ} {ρ β : ℝ} (r : 0 < ρ)
    (w236842 : ∀ y ∈ D.X, ‖c.cd y‖ ≤ β) (H : ∃ σ, DifferentiableOn ℂ σ (ball w₀ ρ) ∧ σ w₀ = c.cd (t *ᵥ c.pt v) ∧
      ∀ w ∈ ball w₀ ρ, σ w ∈ c.Ω ∧ v343061 θ i₀ (c.pt (σ w)) ∘ I = w) :
    1 ≤ ‖(fderiv ℂ (fun v => v343061 θ i₀ (t *ᵥ c.pt v) ∘ I) v).det‖ * (c.N.factorial * (2 * β / ρ) ^ c.N) := by
  obtain ⟨σ, h1, h2, h3⟩ := H
  have w344810 := w964983.P.w049875 w425014
  have m := c.bij.2 _ (w425014.2 _ (c.bij.1 v w573381).1)
  have e : c.cd (t⁻¹ *ᵥ c.pt (σ w₀)) = v := by rw [h2, m.2.1, mulVec_mulVec, nonsing_inv_mul _ w425014.1.1, one_mulVec, (c.bij.1 v w573381).2]
  have d : DifferentiableAt ℂ (fun v => v343061 θ i₀ (t *ᵥ c.pt v) ∘ I) v :=
    (DifferentiableAt.comp (g := fun v => v343061 θ i₀ (c.pt v) ∘ I) v (w464246 c hA I m.1 (m.2.1.symm ▸ n)).differentiableAt
      (w384949.w628987 D c t w425014 v w573381).1.differentiableAt).congr_of_eventuallyEq
      (mem_of_superset (c.op.1.mem_nhds w573381) fun x a => congrArg (v343061 θ i₀ · ∘ I) (c.bij.2 _ (w425014.2 _ (c.bij.1 x a).1)).2.1.symm)
  rw [← e] at d ⊢
  refine w004499 (σ := fun w => c.cd (t⁻¹ *ᵥ c.pt (σ w))) d (fun w a =>
    (w384949.w628987 D c _ w344810 _ (h3 w a).1).1.differentiableAt.comp_differentiableWithinAt w (h1 w a)) r fun w a => ?_
  have k := w344810.2 _ (c.bij.1 _ (h3 w a).1).1
  refine ⟨w236842 _ k, ?_⟩
  rw [(c.bij.2 _ k).2.1, mulVec_mulVec, mul_nonsing_inv _ w425014.1.1, one_mulVec]
  exact (h3 w a).2
omit c h hA
theorem w705565 : w143419 θ i₀ = fun u => u i₀ = 1 ∧ w547025 D.X θ θ (u, u) := funext fun u => propext
  ⟨fun ⟨x, m, n, e⟩ => e ▸ ⟨div_self n, x, m, _, _, inv_ne_zero n, inv_ne_zero n,
    Prod.ext (funext fun _ => div_eq_inv_mul _ _) (funext fun _ => div_eq_inv_mul _ _)⟩, fun ⟨o, x, m, s, _, _, _, e⟩ => by
    obtain rfl : u = s • θ x := congrArg Prod.fst e
    have n := right_ne_zero_of_mul_eq_one o
    exact ⟨x, m, n, funext fun b => (div_eq_iff n).2 (by
      rw [Pi.smul_apply, smul_eq_mul, mul_right_comm, show s * θ x i₀ = 1 from o, one_mul])⟩⟩
theorem v182749 {α : w427199 D.n ℚ} (h : D.v463352 D α) : w271790 D D α 0 := by
  refine ⟨h.2.2.1, ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩, fun y m => (add_zero (w343542 α *ᵥ y)).symm ▸ h.2.2.2 y m⟩
  have b : D.Sub ⊥ := fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨b, zero_mem _⟩ : D.v804134 0 ≤ ⊥) u), mulVec_zero]
theorem v952775 {m b N : ℕ} {e d s : ℝ} (e0 : 0 < e) (em : e ≤ m) (s0 : 0 < s) (hs : s ≤ (m * (1 + m / e)) ^ m) (n1 : N.factorial ≤ m)
    (l : 4 * m * m ≤ b) (d0 : 0 ≤ d) (h : 1 ≤ d * (N.factorial * (2 * m / (s⁻¹ * (s⁻¹ / 2))) ^ N)) : (e / b) ^ b ≤ d := by
  have m1 : 1 ≤ m := N.factorial_pos.trans_le n1
  have w570428 := N.self_le_factorial.trans n1
  have w066881 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 m1
  have l' : (4 : ℝ) * m * m ≤ b := by exact_mod_cast l
  have w747348 : 4 * m ≤ b / e := (le_div_iff₀ e0).2 (by nlinarith)
  have w583709 : m * (1 + m / e) ≤ b / e := by
    rw [one_add_div e0.ne', ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) e0.le
  have w462446 := hs.trans (pow_le_pow_left₀ (by positivity) w583709 m)
  have w810668 : (N.factorial : ℝ) ≤ b / e := (Nat.cast_le.2 n1).trans (by linarith)
  rw [← inv_div, inv_pow]
  generalize b / e = B at *
  have w277002 : 1 ≤ B := by linarith
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  refine h.trans (mul_le_mul_of_nonneg_left (le_trans ?_ (pow_le_pow_right₀ w277002 (show (m + m + 1) * N + 1 ≤ b by nlinarith))) d0)
  rw [show 2 * m / (s⁻¹ * (s⁻¹ / 2)) = s * s * (4 * m) by field_simp; norm_num, pow_succ', pow_mul, pow_succ, pow_add]
  gcongr
theorem w160126 (j R : ℕ) : A (j + 1) R = A 1 (A j R) := Function.iterate_succ_apply' _ _ _

theorem v511422 (w457948 : v783488.v824674) (w620623 : w496632) {F : ℕ → ℕ} {S : w911996} (g : w265480 F) (nm : w451509 F S) (w589918 : w832119 F) : w412175 (w733626 F) S := by
  intro D R b sd l c hc x hx t i₀ w425014 u1 n
  have B := sd.1
  have r1 : 3 ≤ R := le_trans (by norm_num) B
  have lv : v080436 3 R := ⟨three_pos, dvd_rfl, r1⟩
  have h := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨-, -, -, -, w499379⟩ := w457948 D c
  have hA := fun k => (w499379 _).1 (h.w499379 k).1
  have w447294 := nm.nm D 3 R sd lv
  have w779923 := nm.w779923 D D 1 0 3 3 R sd sd lv lv (fun i j => by
    rw [one_apply]; split_ifs
    exacts [Int.cast_one (R := ℚ) ▸ w060607.w511838 (by simp; omega) (by omega), w060607.w031921 (by omega)])
    (K.w779472.v665726 (s := K.w975141 B)).al (v182749 w597340)
  rw [show (fun y => (S.C D).θ 3 (w343542 (1 : w427199 D.n ℚ) *ᵥ y + 0)) = (S.C D).θ 3 from
    funext fun y => congrArg _ ((add_zero _).trans (w129485 y))] at w779923
  have w971503 : w524132 (F R) := (w099830 g sd 1).1
  have : K.w219439 (K.w601798 g B) ((S.C D).r 3) 1 := ⟨w447294.r⟩
  have : K.w219439 (K.w601798 g B) c.N 0 := ⟨le_trans (by
    simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1) sd.2.1.1⟩
  obtain ⟨m, m1, w066881, w894543, w258653, w743280⟩ : ∃ m : ℕ, 2 ^ (S.C D).r 3 ≤ m ∧ c.N.factorial ≤ m ∧ 4 * m * m ≤ b ∧ A 1 (A 40 (F R)) ≤ m ∧
      ∀ y ∈ D.X, ‖c.cd y‖ ≤ m := ⟨(K.w601798 g B).v836415 7, K.o097893 _ _ 7, K.o097893 _ _ 7, (K.o097893 (K.w601798 g B) _ 9).trans (w298627 g l),
    (w160126 40 _).ge.trans (w283641 g R (i := 1) (k := 7)), fun y a => (((w589918.at g sd 0 7).2 c hc).2.2 y a).1⟩
  have m0 : 1 ≤ m := Nat.one_le_two_pow.trans m1
  have w399601 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 m0
  obtain ⟨v, w573381, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = x := ⟨_, (c.bij.2 x hx.1).1, (c.bij.2 x hx.1).2.1⟩
  rw [(c.bij.1 v w573381).2]
  have w223984 := w425014.2 _ hx.1
  obtain ⟨T, hT, w382937⟩ := Finset.exists_max_image _ (fun T : Finset _ => ∏ i ∈ T, ‖(S.C D).θ 3 (t *ᵥ c.pt v) i‖ / ‖(S.C D).θ 3 (t *ᵥ c.pt v)‖)
    ((h.model.w344779 _ w223984).imp fun _ => And.left)
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 (w447294.one T hT)
  have e1 : w644468 (S.C D) (t *ᵥ c.pt v) ≤ m * ‖v343061 ((S.C D).θ 3) i₀ (t *ᵥ c.pt v) j‖ := (Finset.sum_le_card_nsmul _ _ _ w382937).trans (by
    rw [nsmul_eq_mul, Finset.prod_singleton]
    refine mul_le_mul (Nat.cast_le.2 ((Finset.card_le_univ _).trans (by rwa [Fintype.card_finset, Fintype.card_fin])))
      (le_of_le_of_eq ?_ (norm_div _ _).symm) (by positivity) m.cast_nonneg
    exact div_le_div_of_nonneg_left (norm_nonneg _) (norm_pos_iff.2 n) (norm_le_pi_norm _ i₀))
  have e0 : 0 ≤ w644468 (S.C D) (t *ᵥ c.pt v) := Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
  generalize w644468 (S.C D) (t *ᵥ c.pt v) = e at e0 e1 ⊢
  rcases e0.eq_or_lt with rfl | e0
  · exact ⟨fun _ => i₀, by rw [zero_div, zero_pow (by nlinarith)]; exact norm_nonneg _⟩
  have t0 : 0 < m / e := by positivity
  have e2 : 1 ≤ m / e * ‖v343061 ((S.C D).θ 3) i₀ (t *ᵥ c.pt v) j‖ := by rwa [div_mul_eq_mul_div, one_le_div e0]
  have s1 : m / e ≤ (m * (1 + m / e)) ^ m := le_trans (by nlinarith) (le_self_pow₀ (by nlinarith) (by omega))
  have s0 := t0.trans_le s1
  obtain ⟨I, hI⟩ := w258362 (w693945.w641148 w971503) (S := w284578 (w143419 ((S.C D).θ 3) i₀) {j} c.N) (w705565 (θ := (S.C D).θ 3) ▸ w654606 K.v783589.w175094 w971503 w447294.r w779923 i₀ _)
    (w267333 c h hA w620623 hT) (fun τ τ' s _ le p u a a' k => p u a a' fun i o η q =>
      (k i o η q).trans (mul_le_mul_of_nonneg_right le ((norm_nonneg _).trans q))) w258653 t0.le le_rfl _ ⟨_, w223984, n, rfl⟩ u1
    fun i o η q => e2.trans (mul_le_mul_of_nonneg_left (Finset.mem_singleton.1 o ▸ q) t0.le)
  refine ⟨I, v952775 e0 (e1.trans (mul_le_of_le_one_right m.cast_nonneg (u1 j))) s0 le_rfl w066881 w894543 (norm_nonneg _)
    (low c hA w425014 w573381 n (by positivity) w743280 (v762676 c h hA hT w223984 n s0 (fun k o => ?_) fun w w' a a' p p' => ?_))⟩
  · rw [Finset.mem_singleton.1 o, inv_le_iff_one_le_mul₀' s0]
    exact e2.trans (mul_le_mul_of_nonneg_right s1 (norm_nonneg _))
  · exact (pi_norm_le_iff_of_nonneg (by positivity)).2 (hI w w' _ _ a a' (mul_inv_cancel₀ s0.ne').le
      (fun i => (norm_le_pi_norm (w - _) i).trans p) (fun i => (norm_le_pi_norm (w' - _) i).trans p') (norm_nonneg _)
      (norm_le_pi_norm (w ∘ I - w' ∘ I)))

end w399838.w276988.w304435
