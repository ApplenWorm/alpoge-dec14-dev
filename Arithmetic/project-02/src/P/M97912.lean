import P.M96740

noncomputable section

open Set Filter Topology Metric Polynomial Complex

namespace w439130.w705092.w823593.w659667

variable {k d : ℕ}

private theorem w626644 (hk : 0 < k) (u : w209440 k d) (T : ℂ) : (u.F T).natDegree = k := by
  have h1 : (X ^ k - C (T ^ (k + 1)) : ℂ[X]).degree = k := degree_X_pow_sub_C hk _
  have h2 : (∑ p : v167553 k, C (u.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)).degree <
      (X ^ k - C (T ^ (k + 1)) : ℂ[X]).degree := by
    rw [h1]
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).2 fun p _ => ?_
    exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 p.1.2.isLt)
  unfold w209440.F
  rw [natDegree_add_eq_left_of_degree_lt h2, natDegree_eq_of_degree_eq_some h1]

private theorem w729802 (β : ℂ) {r : ℝ} (hr : 0 < r) :
    IsConnected (ball β r \ {β}) := by
  have e : ball β r \ {β} = (fun p : ℝ × ℝ => β + p.1 * exp (p.2 * I)) '' (Ioo 0 r ×ˢ univ) := by
    ext t
    constructor
    · rintro ⟨ht, w713276⟩
      refine ⟨(‖t - β‖, arg (t - β)), ⟨⟨norm_pos_iff.2 (sub_ne_zero.2 w713276), ?_⟩, trivial⟩, ?_⟩
      · rwa [mem_ball, dist_eq_norm] at ht
      · simp only [norm_mul_exp_arg_mul_I]
        ring
    · rintro ⟨p, ⟨⟨hp0, hpr⟩, -⟩, rfl⟩
      have hn : ‖(p.1 : ℂ) * exp (p.2 * I)‖ = p.1 := by
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hp0.le]
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hn]
        exact hpr
      · intro h
        have h' : (p.1 : ℂ) * exp (p.2 * I) = 0 := by
          simpa using congrArg (· - β) (mem_singleton_iff.1 h)
        rw [h', norm_zero] at hn
        exact hp0.ne hn
  rw [e]
  exact ((isConnected_Ioo hr).prod isConnected_univ).image _ (by fun_prop)

private theorem w597778 (hk : 0 < k) (u : w209440 k d) (β : ℂ) (hβ : (u.F β).Separable) :
    Nat.card ((fun z : {z : (w209440 k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹' {(u, β)}) = k := by
  have w713276 : u.F β ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [w626644 hk]; exact hk)
  let e : ((fun z : {z : (w209440 k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹' {(u, β)}) ≃
      (u.F β).rootSet ℂ :=
    { toFun := fun z => ⟨z.1.1.2, by
        have h1 : z.1.1.1 = (u, β) := z.2
        have h2 := z.1.2
        rw [h1] at h2
        rw [mem_rootSet]
        exact ⟨w713276, by simpa [IsRoot] using h2⟩⟩
      invFun := fun Y => ⟨⟨((u, β), Y.1), by
        have := (mem_rootSet.1 Y.2).2
        simpa [IsRoot] using this⟩, rfl⟩
      left_inv := fun z => Subtype.ext (Subtype.ext (Prod.ext (z.2 : z.1.1.1 = (u, β)).symm rfl))
      right_inv := fun Y => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hβ (IsAlgClosed.splits _),
    w626644 hk]

private theorem w291989 {I : Type} [TopologicalSpace I] [DiscreteTopology I] (u : w209440 k d)
    {U : Set (w209440 k d × ℂ)}
    (H : (fun z : {z : (w209440 k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹' U ≃ₜ U × I)
    (hH : ∀ x, (H x).1.1 = (fun z : {z : (w209440 k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) x)
    {O : Set ℂ} (hO : IsConnected O) (w535117 : ∀ T ∈ O, (u, T) ∈ U ∧ (u.F T).Separable) :
    Nat.card (ConnectedComponents (u.w482450 O)) = Nat.card I := by
  have hmem : ∀ z : u.w482450 O, z.1.1 ∈ O ∧ (u.F z.1.1).Separable ∧ (u.F z.1.1).IsRoot z.1.2 := fun z => z.2
  have w455385 : ∀ w : ℂ × ℂ, w.1 ∈ O ∧ (u.F w.1).Separable ∧ (u.F w.1).IsRoot w.2 → w ∈ u.w482450 O :=
    fun w h => h
  let P : u.w482450 O → (fun z : {z : (w209440 k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹' U :=
    fun z => ⟨⟨((u, z.1.1), z.1.2), (hmem z).2.2⟩, (w535117 _ (hmem z).1).1⟩
  have hPc : Continuous P := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    fun_prop
  let φ : u.w482450 O → I := fun z => (H (P z)).2
  have hφ : Continuous φ := (H.continuous.comp hPc).snd
  let Q : I → O → (fun z : {z : (w209440 k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹' U :=
    fun i t => H.symm (⟨(u, t.1), (w535117 _ t.2).1⟩, i)
  have hQ : ∀ i t, (Q i t).1.1.1 = (u, t.1) := by
    intro i t
    have := hH (H.symm (⟨(u, t.1), (w535117 _ t.2).1⟩, i))
    rw [Homeomorph.apply_symm_apply] at this
    exact this.symm
  let s : I → O → u.w482450 O := fun i t => ⟨(t.1, (Q i t).1.1.2), by
    have h2 := (Q i t).1.2
    rw [hQ i t] at h2
    exact w455385 _ ⟨t.2, (w535117 _ t.2).2, h2⟩⟩
  have w890153 : ∀ i, Continuous (s i) := by
    intro i
    refine Continuous.subtype_mk (Continuous.prodMk continuous_subtype_val ?_) _
    exact ((H.symm.continuous.comp (Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _)
      continuous_const)).subtype_val.subtype_val).snd
  have w398641 : ∀ i t, φ (s i t) = i := by
    intro i t
    have : P (s i t) = Q i t := Subtype.ext (Subtype.ext (Prod.ext (hQ i t).symm rfl))
    show (H (P (s i t))).2 = i
    rw [this]
    simp only [Q, Homeomorph.apply_symm_apply]
  have w541136 : ∀ z : u.w482450 O, s (φ z) ⟨z.1.1, (hmem z).1⟩ = z := by
    intro z
    have hPz : H (P z) = (⟨(u, z.1.1), (w535117 _ (hmem z).1).1⟩, φ z) :=
      Prod.ext (Subtype.ext (hH (P z))) rfl
    have : Q (φ z) ⟨z.1.1, (hmem z).1⟩ = P z := H.symm_apply_eq.2 hPz.symm
    apply Subtype.ext
    refine Prod.ext rfl ?_
    show (Q (φ z) ⟨z.1.1, (hmem z).1⟩).1.1.2 = z.1.2
    rw [this]
  have hconn : ∀ i, IsPreconnected (range (s i)) := by
    intro i
    have := isConnected_iff_connectedSpace.1 hO
    exact isPreconnected_range (w890153 i)
  have hinj : Function.Injective hφ.connectedComponentsLift := by
    intro a b hab
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨z', rfl⟩ := ConnectedComponents.surjective_coe b
    rw [hφ.connectedComponentsLift_apply_coe, hφ.connectedComponentsLift_apply_coe] at hab
    have h1 : z ∈ range (s (φ z)) := ⟨_, w541136 z⟩
    have h2 : z' ∈ range (s (φ z)) := by rw [hab]; exact ⟨_, w541136 z'⟩
    exact ConnectedComponents.coe_eq_coe'.2 ((hconn _).subset_connectedComponent h2 h1)
  have hsurj : Function.Surjective hφ.connectedComponentsLift := by
    intro i
    obtain ⟨t, ht⟩ := hO.nonempty
    exact ⟨(s i ⟨t, ht⟩ : ConnectedComponents (u.w482450 O)), by
      rw [hφ.connectedComponentsLift_apply_coe, w398641]⟩
  exact Nat.card_eq_of_bijective _ ⟨hinj, hsurj⟩

theorem w469197 (hk : 0 < k)
    (hcov : IsCoveringMapOn (fun z : {z : (w209440 k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1)
      {w | (w.1.F w.2).Separable})
    (hopen : IsOpen {w : w209440 k d × ℂ | (w.1.F w.2).Separable}) (u : w209440 k d) (β : ℂ)
    (hβ : (u.F β).Separable) : u.w744116 β k := by
  obtain ⟨hdisc, U, hxU, hU, -, H, hH⟩ := hcov (u, β) hβ
  have hO : IsOpen {T : ℂ | (u, T) ∈ U ∧ (u.F T).Separable} :=
    (hU.inter hopen).preimage (continuous_const.prodMk continuous_id)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hO β ⟨hxU, hβ⟩
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  rw [w291989 u H hH (w729802 β hr.1)
    (fun T hT => hball (ball_subset_ball hr.2.le hT.1)), w597778 hk u β hβ]

end w439130.w705092.w823593.w659667
