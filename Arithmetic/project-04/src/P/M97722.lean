import P.M51216

noncomputable section

open Set Filter Topology Metric

namespace w439130.w705092.w057328
open w772194 (v506607 w142498)

private theorem w814942 {Y : Type} {σ σ' : ℂ → Y} {φ : Y → ℝ} {a b : ℝ}
    (he : σ =ᶠ[𝓝[≠] (0 : ℂ)] σ') (ha : w253765 σ φ a) (hb : w253765 σ' φ b) : a = b := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨c', hc'⟩ := hb
  by_contra hab
  have hsq : Tendsto (fun s : ℂ => ‖s‖ ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℂ => ‖s‖ ^ 2) (𝓝 0) (𝓝 (‖(0 : ℂ)‖ ^ 2)) :=
        (continuous_norm.pow 2).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 hs)
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  have w463900 := (Real.tendsto_log_nhdsNE_zero.comp hsq).eventually
    (eventually_le_atBot (-(|c| + |c'| + 1) / |a - b|))
  obtain ⟨s, hs1, w344415, w874173, w122819⟩ := (hc.and (hc'.and (he.and w463900))).exists
  set L := Real.log (‖s‖ ^ 2)
  have hL : L ≤ -(|c| + |c'| + 1) / |a - b| := w122819
  have hab' : |(a - b) * L| ≤ |c| + |c'| := by
    rw [w874173] at hs1
    calc |(a - b) * L| = |(φ (σ' s) - b * L) - (φ (σ' s) - a * L)| := by ring_nf
      _ ≤ |φ (σ' s) - b * L| + |φ (σ' s) - a * L| := abs_sub _ _
      _ ≤ |c| + |c'| := by linarith [le_abs_self c, le_abs_self c']
  have w301792 : L < 0 := hL.trans_lt (div_neg_of_neg_of_pos (by linarith [abs_nonneg c, abs_nonneg c']) hpos)
  rw [abs_mul, abs_of_neg w301792] at hab'
  have : |c| + |c'| + 1 ≤ |a - b| * -L := by
    rw [le_div_iff₀ hpos] at hL
    linarith
  linarith

private theorem w058224 {X : Type} [TopologicalSpace X] (A : v298554 X) {σ σ' : ℂ → X}
    {P : A.G → Prop} (he : σ =ᶠ[𝓝[≠] (0 : ℂ)] σ') (h : A.v858877 σ P) : A.v858877 σ' P := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 he
  filter_upwards [h, Ioo_mem_nhdsGT hε] with r hr hrε γ hγ hπ g hg
  refine hr γ hγ (fun θ hθ => (hπ θ hθ).trans (hball ⟨?_, ?_⟩).symm) g hg
  · simp [norm_circleMap_zero, abs_of_pos hrε.1, hrε.2]
  · exact circleMap_ne_center hrε.1.ne'

private theorem w785089 (w539082 : w506709) {X : Type} [TopologicalSpace X] (A : v298554 X)
    (j : ℕ) (σ : ℂ → A.v752461 j) (hσ : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ γ : ℝ → A.Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) ∧
      (∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = (A.proj j ∘ σ) (circleMap 0 r θ)) ∧
      ∃ g ∈ A.N j, γ (2 * Real.pi) = g • γ 0 := by
  have w062960 : IsCoveringMap (Quotient.mk'' : A.Z → A.v752461 j) :=
    isCoveringMap_iff_isCoveringMapOn_univ.2 (w539082 X A j).2.2.2.1.covering
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hσ
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hpos : 0 < 2 * Real.pi := by positivity
  have hcont : Continuous fun t : unitInterval => σ (circleMap 0 r (2 * Real.pi * t)) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have : ContinuousAt σ (circleMap 0 r (2 * Real.pi * t)) :=
      hball ⟨by simp [norm_circleMap_zero, abs_of_pos hr.1, hr.2], circleMap_ne_center hr.1.ne'⟩
    exact ContinuousAt.comp (f := fun t : unitInterval => circleMap 0 r (2 * Real.pi * t)) this
      ((continuous_circleMap 0 r).comp (continuous_const.mul continuous_subtype_val)).continuousAt
  let c : C(unitInterval, A.v752461 j) := ⟨_, hcont⟩
  obtain ⟨Γ, hΓ, -⟩ := w062960.exists_path_lifts c (c 0).out (Quotient.out_eq _).symm
  have w107990 : ∀ t, (Quotient.mk'' (Γ t) : A.v752461 j) = σ (circleMap 0 r (2 * Real.pi * t)) :=
    fun t => congrFun hΓ t
  refine ⟨fun θ => Γ (projIcc 0 1 zero_le_one (θ / (2 * Real.pi))), ?_, ?_, ?_⟩
  · exact (Γ.continuous.comp (continuous_projIcc.comp (continuous_id.div_const _))).continuousOn
  · intro θ hθ
    have w425588 : θ / (2 * Real.pi) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hθ.1 hpos.le, (div_le_one hpos).2 hθ.2⟩
    show A.proj j (Quotient.mk'' (Γ _)) = _
    rw [w107990, projIcc_of_mem _ w425588]
    simp [mul_div_cancel₀ _ hpos.ne']
  · have e : (Quotient.mk'' (Γ 1) : A.v752461 j) = Quotient.mk'' (Γ 0) := by
      rw [w107990, w107990]
      simpa using congrArg σ (periodic_circleMap 0 r 0)
    obtain ⟨g, hg⟩ := Quotient.exact e
    refine ⟨g, g.2, ?_⟩
    simp only [div_self hpos.ne', zero_div, projIcc_left, projIcc_right]
    exact hg.symm

theorem w442891 : w569542 := by
  intro w539082 w938648 w324082 w215563 n N X _ U A T θ a hU hcov hθ w557112
  obtain ⟨h, w245098, w713276, w691869⟩ := w324082 n N X U T hU hcov
  have hloc : ∀ γ (w183258 : v506607 n), ∃ ρ > (0 : ℝ), ∃ mm : (Fin n → ℕ) → A.G,
      w183258 ∈ ball (T γ).c (2 * (T γ).r) → ∀ ζ, w889499 (T γ) ζ → ζ 0 ∈ ball w183258 ρ →
        A.v858877 ((T γ).ι ∘ ζ) (IsConj (mm fun i => a γ i * analyticOrderNatAt (fun s => ζ s i) 0)) := by
    intro γ w183258
    by_cases hz : w183258 ∈ ball (T γ).c (2 * (T γ).r)
    · obtain ⟨ρ, hρ, mm, hmm⟩ := w215563 n X U A (T γ) θ (a γ) hU (hcov.1 γ) (hθ γ) w557112 w183258 hz
      exact ⟨ρ, hρ, mm, fun _ => hmm⟩
    · exact ⟨1, one_pos, fun _ => 1, fun h => absurd h hz⟩
  choose ρ hρ mm hmm using hloc
  have hsub : ∀ γ, ∃ t : Finset (v506607 n), (∀ x ∈ t, x ∈ closedBall (T γ).c (T γ).r) ∧
      closedBall (T γ).c (T γ).r ⊆ ⋃ x ∈ t, ball x (ρ γ x) := fun γ =>
    (isCompact_closedBall _ _).elim_nhds_subcover _ fun x _ => ball_mem_nhds x (hρ γ x)
  choose t ht w125714 using hsub
  refine ⟨h, w245098, w713276, fun m => ?_⟩
  let F : Set A.G := {g | g ≠ 1 ∧ ∃ γ, ∃ w183258 ∈ t γ, ∃ v : Fin n → Fin ⌈m⌉₊, g = mm γ w183258 fun i => v i}
  have hF : F.Finite := (Set.finite_range fun p : (γ : Fin N) × (t γ) × (Fin n → Fin ⌈m⌉₊) =>
      mm p.1 p.2.1 fun i => p.2.2 i).subset (by
    rintro g ⟨-, γ, w183258, w856923, v, rfl⟩
    exact ⟨⟨γ, ⟨w183258, w856923⟩, v⟩, rfl⟩)
  have w000881 : ∀ᶠ j in atTop, ∀ g ∈ F, g ∉ A.N j :=
    (eventually_all_finite hF).2 fun g hg => A.residual.2 g hg.1
  filter_upwards [w000881] with j hj
  intro σ b hσ hh hb
  by_contra hcon
  obtain ⟨w055743, w367314⟩ := not_or.1 hcon
  replace w367314 := lt_of_not_ge w367314
  have hpr : IsCoveringMap (A.proj j) := (w539082 X A j).2.2.1
  have hτ : U.w650034 (A.proj j ∘ σ) :=
    ⟨hσ.1.mono fun s hs => ⟨hpr.continuous.continuousAt.comp hs.1, hs.2⟩, hσ.2⟩
  obtain ⟨γ, ζ, hζ, w396909, w543350⟩ := w691869 (A.proj j ∘ σ) hτ hh
  obtain ⟨-, w472461⟩ := w938648 n X U (T γ) θ (a γ) ζ hU (hcov.1 γ) (hθ γ) hζ
  have hbv := w814942 w543350 hb w472461
  obtain ⟨w183258, w460722, w856923⟩ : ∃ w183258 ∈ t γ, ζ 0 ∈ ball w183258 (ρ γ w183258) := by
    simpa using w125714 γ w396909
  have w660186 : w183258 ∈ ball (T γ).c (2 * (T γ).r) :=
    closedBall_subset_ball (by linarith [(hcov.1 γ).2.1]) (ht γ w183258 w460722)
  have h1 := w058224 A w543350.symm (hmm γ w183258 w660186 ζ hζ w856923)
  have h2 := w557112 _ b hτ hb
  have h3 := w785089 w539082 A j σ (hσ.1.mono fun s hs => hs.1)
  obtain ⟨r, hr1, w367731, lift, hlc, w567376, g, w469849, hg⟩ := (h1.and (h2.and h3)).exists
  have c1 := hr1 lift hlc w567376 g hg
  have hg1 : g ≠ 1 := fun e => w055743 ((w367731 lift hlc w567376 g hg).1 e)
  have w230514 : ∀ i, a γ i * analyticOrderNatAt (fun s => ζ s i) 0 < ⌈m⌉₊ := by
    intro i
    have hle : ((a γ i * analyticOrderNatAt (fun s => ζ s i) 0 : ℕ) : ℝ) ≤
        ((∑ k, a γ k * analyticOrderNatAt (fun s => ζ s k) 0 : ℕ) : ℝ) := by
      exact_mod_cast Finset.single_le_sum (f := fun k => a γ k * analyticOrderNatAt (fun s => ζ s k) 0)
        (fun k _ => Nat.zero_le _) (Finset.mem_univ i)
    exact_mod_cast (hle.trans_lt (by linarith)).trans_le (Nat.le_ceil m)
  have w118301 : mm γ w183258 (fun i => a γ i * analyticOrderNatAt (fun s => ζ s i) 0) ∈ F :=
    ⟨fun e => hg1 (isConj_one_right.1 (e ▸ c1)), γ, w183258, w460722, fun i => ⟨_, w230514 i⟩, rfl⟩
  refine hj _ w118301 ?_
  obtain ⟨c, hc⟩ := isConj_iff.1 (isConj_comm.1 c1)
  rw [← hc]
  exact (A.residual.1 j).1.conj_mem g w469849 c

end w439130.w705092.w057328
