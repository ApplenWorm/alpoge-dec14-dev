import P.M50531

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.M
open Filter Topology RealInnerProductSpace UniformSpace

theorem v729061 {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (T : G → H → H)
    (i : ∀ g a b, ⟪T g a, T g b⟫ = ⟪a, b⟫) (o : ∀ a, T 1 a = a) (m : ∀ g h a, T (g * h) a = T g (T h a)) :
    ∃ π : G →* (H ≃ₗᵢ[ℝ] H), ∀ g a, π g a = T g a := by
  have r : ∀ g a, T g (T g⁻¹ a) = a := fun g a => by rw [← m, mul_inv_cancel, o]
  let E : G → H ≃ₗ[ℝ] H := fun g =>
    { toFun := T g
      invFun := T g⁻¹
      map_add' := fun a b => ext_inner_right ℝ fun w => by rw [← r g w, inner_add_left, i, i, i, inner_add_left]
      map_smul' := fun c a => ext_inner_right ℝ fun w => by
        rw [← r g w, RingHom.id_apply, real_inner_smul_left, i, i, real_inner_smul_left]
      left_inv := fun a => by rw [← m, inv_mul_cancel, o]
      right_inv := r g }
  exact ⟨⟨⟨fun g => (E g).isometryOfInner (i g), LinearIsometryEquiv.ext o⟩, fun g h => LinearIsometryEquiv.ext (m g h)⟩,
    fun _ _ => rfl⟩
theorem w750417 {Δ V : Type} [Group Δ] [SeminormedAddCommGroup V] [InnerProductSpace ℝ V] (ρ : Δ →* (V →ₗ[ℝ] V))
    (h : ∀ g a b, ⟪ρ g a, ρ g b⟫ = ⟪a, b⟫) : ∃ (R : v208099 Δ) (ι : V →ₗ[ℝ] R.H), DenseRange ι ∧ (∀ a b, ⟪ι a, ι b⟫ = ⟪a, b⟫) ∧
      ∀ g a, R.π g (ι a) = ι (ρ g a) := by
  have u : ∀ g, UniformContinuous (ρ g) := fun g => (AddMonoidHomClass.isometry_of_norm (ρ g) fun a => by
    rw [norm_eq_sqrt_real_inner, h, ← norm_eq_sqrt_real_inner]).uniformContinuous
  have c : ∀ g, Continuous (Completion.map (ρ g)) := fun g => Completion.continuous_map
  obtain ⟨π, e⟩ := v729061 (fun g => Completion.map (ρ g)) (fun g a b => Completion.induction_on₂ a b (isClosed_eq
    (((c g).comp continuous_fst).inner ((c g).comp continuous_snd)) (continuous_fst.inner continuous_snd)) fun a b => by
      rw [Completion.map_coe (u g), Completion.map_coe (u g), Completion.inner_coe, Completion.inner_coe, h])
    (fun a => Completion.induction_on a (isClosed_eq (c 1) continuous_id) fun a => by rw [Completion.map_coe (u 1), map_one]; rfl)
    fun g k a => Completion.induction_on a (isClosed_eq (c _) ((c g).comp (c k))) fun a => by
      rw [Completion.map_coe (u _), Completion.map_coe (u _), Completion.map_coe (u _), map_mul]; rfl
  exact ⟨⟨Completion V, π⟩, ⟨⟨(↑), Completion.coe_add⟩, fun c a => Completion.coe_smul c a⟩, Completion.denseRange_coe,
    fun a b => Completion.inner_coe a b, fun g a => (e g _).trans (Completion.map_coe (u g) a)⟩
theorem w373326 {Δ V : Type} [Group Δ] [AddCommGroup V] [Module ℝ V] (B : V → V → ℝ) (s : ∀ a b, B b a = B a b) (p : ∀ a, 0 ≤ B a a)
    (ad : ∀ a b c, B (a + b) c = B a c + B b c) (w942729 : ∀ a b (r : ℝ), B (r • a) b = r * B a b) (ρ : Δ →* (V →ₗ[ℝ] V))
    (h : ∀ g a b, B (ρ g a) (ρ g b) = B a b) : ∃ (R : v208099 Δ) (ι : V →ₗ[ℝ] R.H), DenseRange ι ∧ (∀ a b, ⟪ι a, ι b⟫ = B a b) ∧
      ∀ g a, R.π g (ι a) = ι (ρ g a) := by
  let c : PreInnerProductSpace.Core ℝ V := { inner := B, conj_inner_symm := s, re_inner_nonneg := p, add_left := ad, smul_left := w942729 }
  letI := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ) (c := c)
  letI := InnerProductSpace.ofCore c
  exact w750417 ρ h

theorem w884758 : w214240 := by
  intro Δ G _ _ _ _ p R hd hs
  letI := TopologicalSpace.induced p ‹_›
  have w845117 : IsDenseInducing p := ⟨⟨rfl⟩, hd⟩
  have lim : ∀ v g, ∃ c, Tendsto (R.π · v) (comap p (𝓝 g)) (𝓝 c) := fun v g => by
    have := w845117.comap_nhds_neBot g
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε e => ?_⟩)
    obtain ⟨w, ⟨O, hO, f⟩, d⟩ := hs.exists_dist_lt v (half_pos e)
    have : Tendsto (fun x : G × G => x.1⁻¹ * x.2) (𝓝 g ×ˢ 𝓝 g) (𝓝 1) := inv_mul_cancel g ▸ tendsto_fst.inv.mul tendsto_snd
    obtain ⟨N, hN, s⟩ := mem_prod_self_iff.1 (this hO)
    refine ⟨_, image_mem_map (preimage_mem_comap hN), ?_⟩
    rintro _ ⟨α, a, rfl⟩ _ ⟨β, b, rfl⟩
    have k : R.π α w = R.π β w := (congrArg (R.π α) (f (α⁻¹ * β) (by simpa using s (Set.mk_mem_prod a b))).symm).trans (by
      change (R.π α * R.π _) w = _
      rw [← map_mul, mul_inv_cancel_left])
    have t := dist_triangle_right (R.π α v) (R.π β v) (R.π α w)
    rw [(R.π α).dist_map, k, (R.π β).dist_map] at t
    show dist (R.π α v) (R.π β v) < ε
    linarith
  have c := fun v => w845117.continuous_extend (lim v)
  have e := fun v => w845117.extend_eq' (lim v)
  generalize hT : (fun g v => w845117.extend (R.π · v) g) = T
  replace c : ∀ v, Continuous (T · v) := hT ▸ c
  replace e : ∀ α v, T (p α) v = R.π α v := fun α v => hT ▸ e v α
  have iso : ∀ g, Isometry (T g) := fun g => Isometry.of_dist_eq fun a b => hd.induction_on g
    (isClosed_eq ((c a).dist (c b)) continuous_const) fun α => by rw [e, e, (R.π α).dist_map]
  obtain ⟨π, hπ⟩ := v729061 T (fun g a b => hd.induction_on g (isClosed_eq ((c a).inner (c b)) continuous_const) fun α => by
      rw [e, e, (R.π α).inner_map_map]) (fun a => by rw [← p.map_one, e, map_one]; rfl) fun g h a =>
    hd.induction_on h (isClosed_eq ((c a).comp (continuous_const.mul continuous_id)) ((iso g).continuous.comp (c a))) fun β =>
      hd.induction_on g (isClosed_eq ((c a).comp (continuous_id.mul continuous_const)) (c _)) fun α => by
        rw [← map_mul, e, e, e, map_mul]; rfl
  refine ⟨π, fun α => LinearIsometryEquiv.ext fun v => (hπ _ v).trans (e α v), fun v => ⟨by simpa only [hπ] using c v,
    fun O o f g m => (hπ g v).trans ((isClosed_eq (c v) continuous_const).closure_subset_iff.2 ?_ (hd.open_subset_closure_inter o m))⟩⟩
  rintro _ ⟨a, α, rfl⟩
  exact (e α v).trans (f α a)

theorem gen : w802107 := by
  intro G _ _ _ r hr
  refine ⟨fun x S cl h h1 h2 h3 => ?_, fun R v a g c f t => ?_⟩
  · have cm : ∀ i j k a b, i ≠ j ∧ k ≠ i ∧ k ≠ j → x i j a ∈ S → x j k b ∈ S → x i k (a * b) ∈ S := fun i j k a b d u w =>
      ((h i j d.1).2 a b).2 k d.2.1 d.2.2 ▸ mul_mem (mul_mem (mul_mem u w) (inv_mem u)) (inv_mem w)
    have zp : ∀ i j a (z : ℤ_[r]), i ≠ j → x i j a ∈ S → x i j (z * a) ∈ S := fun i j a z d u =>
      PadicInt.denseRange_natCast.induction_on z (cl.preimage ((h i j d).1.comp (continuous_subtype_val.mul continuous_const))) fun n => by
        rw [PadicInt.coe_natCast]
        induction n with
        | zero =>
          have := ((h i j d).2 0 a).1
          rw [zero_add, right_eq_mul] at this
          rw [Nat.cast_zero, zero_mul, this]; exact one_mem S
        | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, ((h i j d).2 _ a).1]; exact mul_mem ih u
    have w411834 := cm 0 1 2 _ _ (by decide) h1 h2
    have w506672 := cm 1 2 0 _ _ (by decide) h2 h3
    have w049367 := cm 2 0 1 _ _ (by decide) h3 h1
    have w937686 := cm 0 2 1 _ _ (by decide) w411834 w049367
    have w023742 := cm 1 0 2 _ _ (by decide) w506672 w411834
    have w891427 := cm 0 1 2 _ _ (by decide) w937686 h2
    simp only [one_mul, mul_one] at w506672 w049367 w937686 w023742 w891427
    have one : ∀ i j, i ≠ j → x i j (r : ℚ_[r])⁻¹ ∈ S := fun i j d => by
      fin_cases i <;> fin_cases j <;> first | exact (d rfl).elim | assumption
    have w857491 : ∀ n i j, i ≠ j → x i j ((r : ℚ_[r])⁻¹ ^ (n + 1)) ∈ S := fun n => by
      induction n with
      | zero => simpa using one
      | succ n ih =>
        intro i k d
        obtain ⟨j, e⟩ : ∃ j, i ≠ j ∧ k ≠ i ∧ k ≠ j := by revert i k; decide
        exact pow_succ (r : ℚ_[r])⁻¹ (n + 1) ▸ cm i j k _ _ e (ih _ _ e.1) (one _ _ e.2.2.symm)
    intro i j a d
    have r1 : ‖(r : ℚ_[r])‖ < 1 := by first | exact Padic.norm_p_lt_one | exact padicNormE.norm_p_lt_one
    obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one r1).const_mul (a * r)).norm.eventually_le_const
      (by simp : ‖a * r * (0 : ℚ_[r])‖ < 1)).exists
    have := zp i j _ ⟨_, hn⟩ d (w857491 n i j d)
    have w575353 : (r : ℚ_[r]) ≠ 0 := Nat.cast_ne_zero.2 hr.1.ne_zero
    rwa [show ((⟨_, hn⟩ : ℤ_[r]) : ℚ_[r]) * (r : ℚ_[r])⁻¹ ^ (n + 1) = a by
      change a * r * r ^ n * _ = a
      rw [inv_pow, pow_succ', mul_assoc a, mul_inv_cancel_right₀ (mul_ne_zero w575353 (pow_ne_zero _ w575353))]] at this
  · have w857491 : ∀ m : ℕ, R.π (a ^ m) v = v := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, map_mul]; exact (congrArg (R.π (a ^ m)) f).trans ih
    have e : ∀ m : ℕ, dist (R.π (a ^ m * g * (a ^ m)⁻¹) v) v = dist (R.π g v) v := fun m => by
      rw [← (R.π (a ^ m)).dist_map (R.π g v), w857491, map_mul, map_mul, map_inv]
      exact congrArg (fun w => dist (R.π (a ^ m) (R.π g w)) v) ((R.π (a ^ m)).symm_apply_eq.2 (w857491 m).symm)
    have := ((c.tendsto 1).comp t).dist (tendsto_const_nhds (x := v))
    simp only [Function.comp, e, map_one] at this
    exact dist_eq_zero.1 ((tendsto_nhds_unique tendsto_const_nhds this).trans (dist_self v))

end w581521.w926680.M
