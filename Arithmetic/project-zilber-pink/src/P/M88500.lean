import P.M24506

set_option autoImplicit false
noncomputable section
namespace w174642.w247140
open Metric Set Complex Filter Topology v805736
open w810138 (w300491 Lie w499241 w040329 v232593 w668408 slice co w840275 w739387 w199037 v804937 w939296 w080348 w753698)
open scoped Real

lemma lam {K F : Type} [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup F] [NormedSpace ℂ F] {e : ℝ → K}
    (he : Continuous e) : ∃ Λ : C(K, F) →L[ℂ] F, ∀ u, Λ u = ∫ θ in (0 : ℝ)..2 * π, u (e θ) :=
  ⟨LinearMap.mkContinuous ⟨⟨fun u => ∫ θ in (0 : ℝ)..2 * π, u (e θ), fun u v => intervalIntegral.integral_add
      ((u.2.comp he).intervalIntegrable _ _) ((v.2.comp he).intervalIntegrable _ _)⟩,
      fun s u => intervalIntegral.integral_smul s fun θ => u (e θ)⟩ |2 * π - 0| fun u =>
    (intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ => u.norm_coe_le_norm _).trans (mul_comm _ _).le,
    fun _ => rfl⟩

lemma w215508 {m : ℕ} {a w : Fin m → ℂ} {r : ℝ} (hw : w ∈ ball a r) {i : Fin m} {t : ℂ} (ht : t ∈ ball (a i) r) :
    Function.update w i t ∈ ball a r := by
  have hr := pos_of_mem_ball hw
  refine (dist_pi_lt_iff hr).2 fun j => ?_
  rcases eq_or_ne j i with rfl | h
  · rw [Function.update_self]; exact ht
  · rw [Function.update_of_ne h]; exact (dist_pi_lt_iff hr).1 hw j

theorem w957481 (m : ℕ) : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (S : Set (F →L[ℂ] ℂ)) (f : (Fin m → ℂ) → F) (a : Fin m → ℂ) (r : ℝ), 0 < r →
    (∀ u v, (∀ l ∈ S, l u = l v) → u = v) → ContinuousOn f (ball a r) →
    (∀ l ∈ S, ∀ x ∈ ball a r, ∀ i, DifferentiableOn ℂ (fun t => l (f (Function.update x i t))) (ball (a i) r)) →
      AnalyticAt ℂ f a := by
  induction m with
  | zero =>
    intro F _ _ _ S f a r _ _ _ _
    rw [show f = fun _ => f a from funext fun x => congrArg f (Subsingleton.elim _ _)]
    exact analyticAt_const
  | succ m ih =>
    intro F _ _ _ S f a r hr sep hc hd
    obtain ⟨ρ, h0, h1⟩ := exists_between hr
    let K := sphere (a 0) ρ
    let ζ : C(K, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
    have mem : ∀ z ∈ ball (a 0) r, ∀ w ∈ ball (Fin.tail a) r, (Fin.cons z w : Fin (m + 1) → ℂ) ∈ ball a r :=
      fun z hz w hw => (dist_pi_lt_iff hr).2 fun i => Fin.cases hz ((dist_pi_lt_iff hr).1 hw) i
    have w144888 : ContinuousOn (Function.uncurry fun (w : Fin m → ℂ) (θ : K) => f (Fin.cons θ.1 w))
        (ball (Fin.tail a) r ×ˢ univ) :=
      hc.comp (Continuous.finCons (A := fun _ => ℂ) (continuous_subtype_val.comp continuous_snd)
        continuous_fst).continuousOn fun p hp => mem _ (sphere_subset_ball h1 p.2.2) _ hp.1
    let G : (Fin m → ℂ) → C(K, F) := fun w => .mkD (fun θ : K => f (Fin.cons θ.1 w)) 0
    have w659517 : ∀ w ∈ ball (Fin.tail a) r, ∀ θ, G w θ = f (Fin.cons θ.1 w) := fun w hw θ =>
      ContinuousMap.mkD_apply_of_continuous (w144888.comp_continuous (Continuous.prodMk_right w) fun _ => ⟨hw, trivial⟩)
    have aG : AnalyticAt ℂ G (Fin.tail a) :=
      ih _ {l' | ∃ l ∈ S, ∃ θ, l' = l.comp (ContinuousMap.evalCLM ℂ θ)} G _ r hr
        (fun u v h => ContinuousMap.ext fun θ => sep _ _ fun l hl => h _ ⟨l, hl, θ, rfl⟩)
        (ContinuousMap.continuousOn_mkD_of_uncurry _ _ w144888) (by
          rintro _ ⟨l, hl, θ, rfl⟩ w hw i
          refine (hd l hl _ (mem _ (sphere_subset_ball h1 θ.2) _ hw) i.succ).congr fun t ht => ?_
          change l (G (Function.update w i t) θ) = _
          rw [w659517 _ (w215508 hw ht), Fin.cons_update])
    have un : ∀ z ∈ ball (a 0) ρ, IsUnit (ζ - z • (1 : C(K, ℂ))) := fun z hz =>
      (ContinuousMap.isUnit_iff_forall_ne_zero _).2 fun θ e => by
        have : θ.1 = z := (sub_eq_zero.1 e).trans (mul_one z)
        exact (mem_ball.1 hz).ne (this ▸ θ.2)
    have a0 : AnalyticAt ℂ (fun x : Fin (m + 1) → ℂ => x 0) a :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 1) => ℂ) 0).analyticAt a
    have a1 : AnalyticAt ℂ (fun x : Fin (m + 1) → ℂ => Fin.tail x) a := AnalyticAt.pi fun i =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 1) => ℂ) i.succ).analyticAt a
    have w075445 : AnalyticAt ℂ (fun x : Fin (m + 1) → ℂ => Ring.inverse (ζ - x 0 • (1 : C(K, ℂ)))) a :=
      (analyticAt_inverse (un _ (mem_ball_self h0)).unit).comp_of_eq
        (analyticAt_const.sub (a0.smul analyticAt_const)) rfl
    haveI : IsBoundedSMul C(K, ℂ) C(K, F) := .of_norm_smul_le fun u v =>
      (ContinuousMap.norm_le _ (by positivity)).2 fun θ => (norm_smul_le (u θ) (v θ)).trans
        (mul_le_mul (u.norm_coe_le_norm θ) (v.norm_coe_le_norm θ) (norm_nonneg _) (norm_nonneg _))
    haveI : IsScalarTower ℂ C(K, ℂ) C(K, F) := ⟨fun s u v => ContinuousMap.ext fun θ => smul_assoc s (u θ) (v θ)⟩
    let e : ℝ → K := fun θ => ⟨circleMap (a 0) ρ θ, circleMap_mem_sphere _ h0.le θ⟩
    have he : Continuous e := (continuous_circleMap _ _).subtype_mk _
    obtain ⟨Λ, hΛ⟩ := lam (F := F) he
    have key : AnalyticAt ℂ (fun x : Fin (m + 1) → ℂ => (2 * π * I : ℂ)⁻¹ •
        Λ ((I • (ζ - a 0 • (1 : C(K, ℂ))) * Ring.inverse (ζ - x 0 • (1 : C(K, ℂ)))) • G (Fin.tail x))) a :=
      ((Λ.analyticAt _).comp ((analyticAt_const.mul w075445).smul (aG.comp a1))).const_smul
    refine key.congr (mem_of_superset (ball_mem_nhds a h0) fun x hx => sep _ _ fun l hl => ?_)
    have x0 : x 0 ∈ ball (a 0) ρ := (dist_pi_lt_iff h0).1 hx 0
    have w804753 := ball_subset_ball h1.le hx
    have c := ((hd l hl x w804753 0).mono (closedBall_subset_ball h1)).circleIntegral_sub_inv_smul x0
    rw [Function.update_eq_self] at c
    beta_reduce
    rw [map_smul, inv_smul_eq_iff₀ two_pi_I_ne_zero, ← c, hΛ, ← l.intervalIntegral_comp_comm
      (((map_continuous _).comp' he).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have i : Ring.inverse (ζ - x 0 • (1 : C(K, ℂ))) (e θ) = (circleMap (a 0) ρ θ - x 0 * 1)⁻¹ :=
      eq_inv_of_mul_eq_one_right (congrArg (· (e θ)) (Ring.mul_inverse_cancel _ (un _ x0)))
    change l ((I * (circleMap (a 0) ρ θ - a 0 * 1) * Ring.inverse (ζ - x 0 • (1 : C(K, ℂ))) (e θ)) •
      G (Fin.tail x) (e θ)) = deriv (circleMap (a 0) ρ) θ • (circleMap (a 0) ρ θ - x 0)⁻¹ •
        l (f (Function.update x 0 (circleMap (a 0) ρ θ)))
    rw [i, w659517 (Fin.tail x) ((dist_pi_lt_iff hr).2 fun i => (dist_pi_lt_iff hr).1 w804753 i.succ), map_smul, deriv_circleMap, mul_one,
      mul_one, circleMap_sub_center, smul_smul, mul_comm I, ← Fin.update_cons_zero (x 0), Fin.cons_self_tail]

section
variable {m : ℕ} {a : Fin m → ℂ} {r : ℝ}

theorem w124559 {f : (Fin m → ℂ) → ℂ} (hr : 0 < r) (hc : ContinuousOn f (ball a r))
    (hd : ∀ x ∈ ball a r, ∀ i, DifferentiableOn ℂ (fun t => f (Function.update x i t)) (ball (a i) r)) :
    AnalyticAt ℂ f a :=
  w957481 m ℂ {ContinuousLinearMap.id ℂ ℂ} f a r hr (fun _ _ h => h _ rfl) hc (by rintro _ rfl; exact hd)

lemma v532100 {f : (Fin m → ℂ) → ℂ} (h : DifferentiableOn ℂ f (ball a r)) {x : Fin m → ℂ} (hx : x ∈ ball a r) (i : Fin m) :
    DifferentiableOn ℂ (fun t => f (Function.update x i t)) (ball (a i) r) :=
  h.comp (fun t _ => (hasDerivAt_update x i t).differentiableAt.differentiableWithinAt) fun _ ht => w215508 hx ht

theorem w464246 {f : (Fin m → ℂ) → ℂ} {D : Set (Fin m → ℂ)} (h : DifferentiableOn ℂ f D) (hD : D ∈ 𝓝 a) :
    AnalyticAt ℂ f a := by
  obtain ⟨r, hr, s⟩ := Metric.mem_nhds_iff.1 hD
  exact w124559 hr (h.mono s).continuousOn fun x hx i => v532100 (h.mono s) hx i

theorem w575620 {ι : Type} {f : ι → (Fin m → ℂ) → ℂ} {D : Set (Fin m → ℂ)} (h : ∀ i, DifferentiableOn ℂ (f i) D)
    (hD : D ∈ 𝓝 a) {u : ι → ℝ} (hu : Summable u) (b : ∀ i, ∀ x ∈ D, ‖f i x‖ ≤ u i) :
    AnalyticAt ℂ (fun x => ∑' i, f i x) a := by
  obtain ⟨r, hr, s⟩ := Metric.mem_nhds_iff.1 hD
  exact w124559 hr (continuousOn_tsum (fun i => ((h i).mono s).continuousOn) hu fun i x hx => b i x (s hx)) fun x hx j =>
    differentiableOn_tsum_of_summable_norm hu (fun i => v532100 ((h i).mono s) hx j) isOpen_ball
      fun i t ht => b i _ (s (w215508 hx ht))
end

section
variable {E κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype κ] [DecidableEq κ] {x : E}

omit [DecidableEq κ] in
lemma w536605 {Φ : E → κ → κ → ℂ} (h : AnalyticAt ℂ Φ x) (p q : κ) : AnalyticAt ℂ (fun w => Φ w p q) x :=
  (analyticAt_pi_iff (f := fun q w => Φ w p q)).1 ((analyticAt_pi_iff (f := fun p w => Φ w p)).1 h p) q

lemma w980181 {F : E → Matrix κ κ ℂ} (h : ∀ i j, AnalyticAt ℂ (fun w => F w i j) x) :
    AnalyticAt ℂ (fun w => (F w).det) x := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

lemma w498219 {F : E → Matrix κ κ ℂ} (h : ∀ i j, AnalyticAt ℂ (fun w => F w i j) x) (d : (F x).det ≠ 0) (i j : κ) :
    AnalyticAt ℂ (fun w => (F w)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  refine ((w980181 h).inv d).mul (w980181 fun p q => ?_)
  rcases eq_or_ne p j with rfl | e
  · simp only [Matrix.updateRow_self]; exact analyticAt_const
  · simp only [Matrix.updateRow_ne e]; exact h p q
end

variable {g : ℕ}

theorem w667821 (w568345 : w939296) (w412565 : w080348) (w811016 : w753698) {𝔥 : Lie g} {τ₀ : w300491 g} (h : w668408 𝔥 τ₀) :
    ∃ (m : ℕ) (D : Set (Fin m → ℂ)) (Φ : (Fin m → ℂ) → Fin g → Fin g → ℂ) (Ψ : (Fin g → Fin g → ℂ) → Fin m → ℂ),
      IsOpen D ∧ (∀ w ∈ D, AnalyticAt ℂ Φ w ∧ Matrix.of (Φ w) ∈ v232593 𝔥) ∧
        ∀ τ, Matrix.of τ ∈ v232593 𝔥 → AnalyticAt ℂ Ψ τ ∧ Ψ τ ∈ D ∧ Φ (Ψ τ) = τ := by
  obtain ⟨hN, hw, -⟩ := (w811016 g τ₀).2.1 𝔥 h
  obtain ⟨c1, c2, -, -, ⟨O, hO, hd⟩, -⟩ := w568345 g τ₀ h.1
  let b := Module.finBasis ℂ (slice 𝔥 τ₀)
  let E := (slice 𝔥 τ₀).subtype ∘ₗ b.equivFun.symm.toLinearMap
  let E' := LinearMap.toContinuousLinearMap ((Matrix.ofLinearEquiv ℂ).symm.toLinearMap ∘ₗ E)
  have w842049 : ∀ w, E w ∈ slice 𝔥 τ₀ := fun w => (b.equivFun.symm w).2
  have w056248 : ∀ w, (E w).IsSymm := fun w => Submodule.span_induction (p := fun s _ => s.IsSymm) (fun _ h => h.1)
    Matrix.isSymm_zero (fun _ _ _ _ p q => p.add q) (fun s _ _ p => p.smul s) (w842049 w)
  obtain ⟨F, hF⟩ := E.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp b.equivFun.symm.injective))
  let F' := LinearMap.toContinuousLinearMap (F ∘ₗ (Matrix.ofLinearEquiv ℂ).toLinearMap)
  refine ⟨_, E ⁻¹' w739387 τ₀, fun w i j => w840275 τ₀ (E w) i j, fun τ => F' fun i j => co τ₀ (Matrix.of τ) i j, ?_,
    fun w hw' => ⟨AnalyticAt.pi fun i => AnalyticAt.pi fun j => ?_, ?_⟩, fun τ hτ => ?_⟩
  · rw [show E ⁻¹' w739387 τ₀ = E ⁻¹' O from Set.ext fun w => by rw [hd]; exact and_iff_left (w056248 w)]
    exact hO.preimage E'.continuous
  · exact analyticAt_const.add (w498219 (F := fun w => (τ₀ - w199037 τ₀)⁻¹ + E w) (fun p q => analyticAt_const.add
      (w536605 (E'.analyticAt w) p q)) (c2 _ hw').2.2 i j)
  · rw [hw]
    exact (w412565 g 𝔥 τ₀ hN _ (c2 _ hw').1).2 (by rw [(c2 _ hw').2.1]; exact w842049 w)
  · have s := (w412565 g 𝔥 τ₀ hN _ hτ.1).1 (hw ▸ hτ)
    have e : E (b.equivFun ⟨_, s⟩) = co τ₀ (Matrix.of τ) := by simp [E]
    have e' : E (F (co τ₀ (Matrix.of τ))) = co τ₀ (Matrix.of τ) := by
      rw [← e]; exact congrArg E (LinearMap.congr_fun hF _)
    refine ⟨(F'.analyticAt _).comp (AnalyticAt.pi fun i => AnalyticAt.pi fun j => AnalyticAt.sub
      (w498219 (F := fun τ => Matrix.of τ - w199037 τ₀) (fun p q =>
        (w536605 (analyticAt_id (z := τ)) p q).sub (analyticAt_const (v := w199037 τ₀ p q))) (fun d => ?_) i j)
      analyticAt_const), ?_, ?_⟩
    · have := (c2 _ (c1 _ hτ.1).1).2.2
      rw [co, add_sub_cancel, Matrix.det_nonsing_inv, d, Ring.inverse_zero] at this
      exact this rfl
    · change E (F (co τ₀ (Matrix.of τ))) ∈ w739387 τ₀
      rw [e']; exact (c1 _ hτ.1).1
    · change w840275 τ₀ (E (F (co τ₀ (Matrix.of τ)))) = Matrix.of τ
      rw [e']; exact (c1 _ hτ.1).2

theorem w088230 (l1 : v804937) (w568345 : w939296) (w412565 : w080348) (w811016 : w753698) : w005369 := by
  intro g 𝔥 τ₀ h
  obtain ⟨m, D, Φ, Ψ, o, p, q⟩ := w667821 w568345 w412565 w811016 h
  have up : ∀ f, w750543 (v232593 𝔥) f → DifferentiableOn ℂ (fun w => f (Matrix.of (Φ w))) D := fun f hf =>
    DifferentiableOn.comp (g := fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) (f := Φ) hf
      (fun w hw => (p w hw).1.differentiableAt.differentiableWithinAt) fun w hw => (p w hw).2
  have w807418 : ∀ f : w300491 g → ℂ, (∀ w ∈ D, AnalyticAt ℂ (fun w => f (Matrix.of (Φ w))) w) →
      AnalyticOn ℂ (fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) {τ | Matrix.of τ ∈ v232593 𝔥} := fun f hf =>
    AnalyticOn.congr (fun τ hτ => ((hf _ (q τ hτ).2.1).comp (q τ hτ).1).analyticWithinAt) fun τ hτ =>
      congrArg (fun x => f (Matrix.of x)) (q τ hτ).2.2.symm
  refine ⟨fun f hf => w807418 f fun w hw => w464246 (up f hf) (o.mem_nhds hw), fun ι f hf hu =>
    (w807418 (fun τ => ∑' i, f i τ) fun w hw => ?_).differentiableOn⟩
  obtain ⟨u, w592866, b⟩ := hu (v594492 (Matrix.of (Φ w)) + 1)
  have c1 : ContinuousOn (fun w => w040329 (Matrix.of (Φ w))) D :=
    (l1 g).2.2.1.comp (fun w hw => (p w hw).1.continuousAt.continuousWithinAt) fun w hw => (p w hw).2.1
  have c2 : ContinuousAt (fun w => v594492 (Matrix.of (Φ w))) w :=
    (continuous_const.add (continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_trace).continuousAt.comp
      (c1.continuousAt (o.mem_nhds hw))
  exact w575620 (fun i => (up _ (hf i)).mono inter_subset_left)
    (inter_mem (o.mem_nhds hw) (c2.eventually_le_const (lt_add_one _))) w592866 fun i x hx => b i _ (p x hx.1).2 hx.2

end w174642.w247140
