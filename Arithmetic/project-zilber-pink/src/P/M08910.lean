import P.M40516

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.F.w075704

noncomputable section

open Filter Topology w211692.F

theorem w645728 (ρ : ℕ → ℂ) (h : ∀ᶠ m in w947202, ‖ρ m‖ ≤ 1) : ∃ st : ℂ, Tendsto ρ w947202 (𝓝 st) := by
  obtain ⟨st, -, hst⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds
    (Ultrafilter.map ρ (Filter.hyperfilter ℕ)) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
      filter_upwards [h] with m hm
      simpa [Metric.mem_closedBall, dist_zero_right] using hm)
  refine ⟨st, ?_⟩
  rw [Ultrafilter.coe_map] at hst
  exact hst

def v918797 (ℓ : ℕ) : w478944 ℓ where
  r := 0
  p := 0
  lam := fun _ => 0
  c := fun _ => Fin.elim0
  κ := Fin.elim0
  w427085 := fun _ j => j.elim0
  w378891 := tendsto_const_nhds

theorem w002731 {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T w947202 atTop) (S : v623521 N ℓ) :
    w668408 T (v918797 ℓ) S := by
  intro C
  filter_upwards [hT.eventually_ge_atTop 0] with m hm x _
  exact (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hm _)).2 fun j => j.elim0

def w113716 {ℓ : ℕ} (π : w478944 ℓ) (N : ℕ) (i : Fin N) : π.W N →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => w.2.2 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def w426023 {ℓ : ℕ} (π₁ π₂ : w478944 ℓ) (μ : ℕ → ℂ) (hμ : Tendsto μ w947202 (𝓝 0)) : w478944 ℓ where
  r := π₁.r + π₂.r + 1
  p := π₁.p + π₂.p
  lam m := Fin.append (Fin.append (π₁.lam m) (π₂.lam m)) (fun _ => μ m)
  c m := Fin.append (π₁.c m) (π₂.c m)
  κ := Fin.append π₁.κ π₂.κ
  w427085 m j := by
    induction j using Fin.addCases with
    | left i => simpa [Fin.append_left] using π₁.w427085 m i
    | right i => simpa [Fin.append_right] using π₂.w427085 m i
  w378891 := by
    rw [tendsto_pi_nhds]
    intro i
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i => simpa [Fin.append_left] using tendsto_pi_nhds.1 π₁.w378891 i
      | right i => simpa [Fin.append_left, Fin.append_right] using tendsto_pi_nhds.1 π₂.w378891 i
    | right i => simpa [Fin.append_right] using hμ

section join

variable {N ℓ : ℕ} (π₁ π₂ : w478944 ℓ) (μ : ℕ → ℂ) (hμ : Tendsto μ w947202 (𝓝 0))

theorem w142111 (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₁.p) :
    (w426023 π₁ π₂ μ hμ).v885041 m E (Fin.castAdd π₂.p j) = π₁.v885041 m E j := by
  simp [w478944.v885041, w426023, Fin.append_left]

theorem w194947 (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₂.p) :
    (w426023 π₁ π₂ μ hμ).v885041 m E (Fin.natAdd π₁.p j) = π₂.v885041 m E j := by
  simp [w478944.v885041, w426023, Fin.append_right]

theorem w384870 (T : ℕ → ℝ) (S : v623521 N ℓ) (h₁ : w668408 T π₁ S) (h₂ : w668408 T π₂ S) :
    w668408 T (w426023 π₁ π₂ μ hμ) S := by
  intro C
  filter_upwards [h₁ C, h₂ C] with m hm₁ hm₂ x hx
  have a := hm₁ x hx
  have b := hm₂ x hx
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans a)).2 fun j => ?_
  induction j using Fin.addCases with
  | left j => rw [w142111]; exact (norm_le_pi_norm _ j).trans a
  | right j => rw [w194947]; exact (norm_le_pi_norm _ j).trans b

def w106765 : (w426023 π₁ π₂ μ hμ).W N →L[ℂ] π₁.W N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (fun i => w.1 (Fin.castAdd 1 (Fin.castAdd π₂.r i)),
        fun j => w.2.1 (Fin.castAdd π₂.p j), w.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def w613142 : (w426023 π₁ π₂ μ hμ).W N →L[ℂ] π₂.W N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (fun i => w.1 (Fin.castAdd 1 (Fin.natAdd π₁.r i)),
        fun j => w.2.1 (Fin.natAdd π₁.p j), w.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def w086527 : (w426023 π₁ π₂ μ hμ).W N →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => w.1 (Fin.natAdd (π₁.r + π₂.r) (0 : Fin 1))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem w066434 (m : ℕ) (y : X N ℓ) :
    w106765 π₁ π₂ μ hμ ((w426023 π₁ π₂ μ hμ).arg m y) = π₁.arg m y := by
  simp only [w106765, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, w478944.arg]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    simp [w426023, Fin.append_left]
  · funext j
    exact w142111 π₁ π₂ μ hμ m y.2 j

theorem w730252 (m : ℕ) (y : X N ℓ) :
    w613142 π₁ π₂ μ hμ ((w426023 π₁ π₂ μ hμ).arg m y) = π₂.arg m y := by
  simp only [w613142, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, w478944.arg]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    simp [w426023, Fin.append_left, Fin.append_right]
  · funext j
    exact w194947 π₁ π₂ μ hμ m y.2 j

theorem w576502 (m : ℕ) (y : X N ℓ) :
    w086527 π₁ π₂ μ hμ ((w426023 π₁ π₂ μ hμ).arg m y) = μ m := by
  simp only [w086527, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, w478944.arg]
  simp [w426023, Fin.append_right]

theorem w645619 {Φ : π₁.W N → ℂ} (hΦ : AnalyticAt ℂ Φ 0) (L : (w426023 π₁ π₂ μ hμ).W N →L[ℂ] π₁.W N) :
    AnalyticAt ℂ (fun w => Φ (L w)) 0 :=
  AnalyticAt.comp (g := Φ) (f := L) (by rw [map_zero]; exact hΦ) (L.analyticAt 0)

theorem w832035 {Φ : π₂.W N → ℂ} (hΦ : AnalyticAt ℂ Φ 0) (L : (w426023 π₁ π₂ μ hμ).W N →L[ℂ] π₂.W N) :
    AnalyticAt ℂ (fun w => Φ (L w)) 0 :=
  AnalyticAt.comp (g := Φ) (f := L) (by rw [map_zero]; exact hΦ) (L.analyticAt 0)

end join

theorem w409155 : w211692.F.w463443 := by
  intro N ℓ T hT S
  refine ⟨⟨v918797 ℓ, fun _ => 1, w002731 T hT S, analyticAt_const, fun _ => 1, fun _ => one_ne_zero,
    ?_⟩, fun i => ⟨v918797 ℓ, w113716 (v918797 ℓ) N i, w002731 T hT S, (w113716 (v918797 ℓ) N i).analyticAt 0,
    fun _ => 1, fun _ => one_ne_zero, ?_⟩⟩
  · exact Eventually.of_forall fun m x _ => Eventually.of_forall fun y => by simp
  · exact Eventually.of_forall fun m x _ => Eventually.of_forall fun y => by
      simp [w113716, w478944.arg]

theorem w830794 : w211692.F.w328232 := by
  intro N ℓ T _ S a f ⟨π, Φ, hA, hΦ, γ, hγ, w408410⟩
  by_cases h0 : ∀ᶠ m in w947202, a m = 0
  · refine ⟨π, fun _ => 0, hA, analyticAt_const, fun _ => 1, fun _ => one_ne_zero, ?_⟩
    filter_upwards [h0] with m hm x _
    exact Eventually.of_forall fun y => by simp [hm]
  · have w713276 : ∀ᶠ m in w947202, a m ≠ 0 := (Filter.hyperfilter ℕ).eventually_not.2 h0
    refine ⟨π, Φ, hA, hΦ, fun m => if a m = 0 then 1 else a m * γ m, fun m => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · exact one_ne_zero
      · exact mul_ne_zero h (hγ m)
    · filter_upwards [w713276, w408410] with m ham hm x hx
      refine (hm x hx).mono fun y hy => ?_
      simp only [if_neg ham] at hy ⊢
      rw [hy, mul_assoc]

theorem w647006 : w211692.F.w240865 := by
  intro N ℓ T _ S f g ⟨π₁, Φ₁, hA₁, hΦ₁, γ₁, w437305, hf⟩ ⟨π₂, Φ₂, hA₂, hΦ₂, γ₂, w880602, hg⟩
  have hμ : Tendsto (fun _ : ℕ => (0 : ℂ)) w947202 (𝓝 0) := tendsto_const_nhds
  refine ⟨w426023 π₁ π₂ _ hμ, fun w => Φ₁ (w106765 π₁ π₂ _ hμ w) * Φ₂ (w613142 π₁ π₂ _ hμ w),
    w384870 π₁ π₂ _ hμ T S hA₁ hA₂,
    (w645619 π₁ π₂ _ hμ hΦ₁ _).mul (w832035 π₁ π₂ _ hμ hΦ₂ _),
    fun m => γ₁ m * γ₂ m, fun m => mul_ne_zero (w437305 m) (w880602 m), ?_⟩
  filter_upwards [hf, hg] with m hfm hgm x hx
  filter_upwards [hfm x hx, hgm x hx] with y h1 h2
  simp only [w066434, w730252] at h1 h2 ⊢
  rw [h1, h2]
  ring

theorem w023413 {N ℓ : ℕ} (T : ℕ → ℝ) (S : v623521 N ℓ) (f g : ℕ → X N ℓ → ℂ)
    (π₁ : w478944 ℓ) (Φ₁ : π₁.W N → ℂ) (γ₁ : ℕ → ℂ) (π₂ : w478944 ℓ) (Φ₂ : π₂.W N → ℂ) (γ₂ : ℕ → ℂ)
    (hA₁ : w668408 T π₁ S) (hA₂ : w668408 T π₂ S) (hΦ₁ : AnalyticAt ℂ Φ₁ 0) (hΦ₂ : AnalyticAt ℂ Φ₂ 0)
    (w437305 : ∀ m, γ₁ m ≠ 0)
    (hf : w662836 S (fun m x => f m =ᶠ[𝓝 x] fun y => γ₁ m * Φ₁ (π₁.arg m y)))
    (hg : w662836 S (fun m x => g m =ᶠ[𝓝 x] fun y => γ₂ m * Φ₂ (π₂.arg m y)))
    (hle : ∀ᶠ m in w947202, ‖γ₂ m / γ₁ m‖ ≤ 1) :
    w670009 T S (fun m x => f m x + g m x) := by
  obtain ⟨st, hst⟩ := w645728 _ hle
  have hμ : Tendsto (fun m => γ₂ m / γ₁ m - st) w947202 (𝓝 0) := by
    simpa using hst.sub_const st
  refine ⟨w426023 π₁ π₂ _ hμ, fun w => Φ₁ (w106765 π₁ π₂ _ hμ w) +
      (st + w086527 π₁ π₂ _ hμ w) * Φ₂ (w613142 π₁ π₂ _ hμ w),
    w384870 π₁ π₂ _ hμ T S hA₁ hA₂,
    (w645619 π₁ π₂ _ hμ hΦ₁ _).add ((analyticAt_const.add ((w086527 π₁ π₂ _ hμ).analyticAt 0)).mul
      (w832035 π₁ π₂ _ hμ hΦ₂ _)),
    γ₁, w437305, ?_⟩
  filter_upwards [hf, hg] with m hfm hgm x hx
  filter_upwards [hfm x hx, hgm x hx] with y h1 h2
  simp only [w066434, w730252, w576502] at h1 h2 ⊢
  rw [h1, h2]
  have e : γ₁ m * (γ₂ m / γ₁ m) = γ₂ m := by field_simp [w437305 m]
  linear_combination (-Φ₂ (π₂.arg m y)) * e

theorem w709534 : w211692.F.w366484 := by
  intro N ℓ T _ S f g ⟨π₁, Φ₁, hA₁, hΦ₁, γ₁, w437305, hf⟩ ⟨π₂, Φ₂, hA₂, hΦ₂, γ₂, w880602, hg⟩
  by_cases hle : ∀ᶠ m in w947202, ‖γ₂ m / γ₁ m‖ ≤ 1
  · exact w023413 T S f g π₁ Φ₁ γ₁ π₂ Φ₂ γ₂ hA₁ hA₂ hΦ₁ hΦ₂ w437305 hf hg hle
  · have hgt : ∀ᶠ m in w947202, ¬ ‖γ₂ m / γ₁ m‖ ≤ 1 := (Filter.hyperfilter ℕ).eventually_not.2 hle
    have hle' : ∀ᶠ m in w947202, ‖γ₁ m / γ₂ m‖ ≤ 1 := by
      filter_upwards [hgt] with m hm
      rw [not_le] at hm
      rw [← inv_div, norm_inv]
      exact inv_le_one_of_one_le₀ hm.le
    have e : (fun m x => f m x + g m x) = fun m x => g m x + f m x := by
      funext m x
      ring
    rw [e]
    exact w023413 T S g f π₂ Φ₂ γ₂ π₁ Φ₁ γ₁ hA₂ hA₁ hΦ₂ hΦ₁ w880602 hg hf hle'

def w396367 {ℓ : ℕ} (π : w478944 ℓ) (v₂ : Fin ℓ → ℂ) (j : Fin π.p) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I * ∑ i, ((π.κ j i : ℚ) : ℂ) * v₂ i

def w586976 {ℓ : ℕ} (π : w478944 ℓ) (N : ℕ) (v₂ : Fin ℓ → ℂ) : π.W N →L[ℂ] π.W N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (0, fun j => w.2.1 j * w396367 π v₂ j, 0)
      map_add' := fun a b => by ext <;> simp [add_mul]
      map_smul' := fun c w => by ext <;> simp [mul_assoc] }

theorem w722723 {ℓ : ℕ} (π : w478944 ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π.p) :
    HasFDerivAt (fun E : Fin ℓ → ℂ => π.c m j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ∑ i, ((π.κ j i : ℚ) : ℂ) * E i))
      (π.c m j • (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ∑ i, ((π.κ j i : ℚ) : ℂ) * E i) •
        ((2 * (Real.pi : ℂ) * Complex.I) • ∑ i, ((π.κ j i : ℚ) : ℂ) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin ℓ => ℂ) i))) E := by
  have h1 : HasFDerivAt (fun E : Fin ℓ → ℂ => ∑ i, ((π.κ j i : ℚ) : ℂ) * E i)
      (∑ i, ((π.κ j i : ℚ) : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin ℓ => ℂ) i) E :=
    HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply (𝕜 := ℂ) i E).const_mul ((π.κ j i : ℚ) : ℂ)
  exact ((h1.const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp).const_mul (π.c m j)

theorem w340120 {N ℓ : ℕ} (π : w478944 ℓ) (m : ℕ) (y v : X N ℓ) :
    ∃ L : X N ℓ →L[ℂ] π.W N, HasFDerivAt (π.arg m) L y ∧
      L v = (0, fun j => π.v885041 m y.2 j * w396367 π v.2 j, v.1) := by
  have w247376 := hasFDerivAt_pi.2 (w722723 π m y.2)
  have w483761 : HasFDerivAt (π.v885041 m) _ y.2 :=
    w247376.congr_of_eventuallyEq (Eventually.of_forall fun E => by funext j; rfl)
  have hL := (hasFDerivAt_const (π.lam m) y).prodMk
    ((w483761.comp y hasFDerivAt_snd).prodMk hasFDerivAt_fst)
  have hL' : HasFDerivAt (π.arg m) _ y :=
    hL.congr_of_eventuallyEq (Eventually.of_forall fun z => rfl)
  refine ⟨_, hL', ?_⟩
  refine Prod.ext (by simp) (Prod.ext (funext fun j => ?_) (by simp))
  simp [w478944.v885041, w221971, w396367]
  ring

theorem w448607 {N ℓ : ℕ} (π : w478944 ℓ) (m : ℕ) : Continuous (π.arg (N := N) m) :=
  continuous_iff_continuousAt.2 fun y => by
    obtain ⟨L, hL, -⟩ := w340120 π m y 0
    exact hL.continuousAt

theorem w077567 {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T w947202 atTop) (S : v623521 N ℓ) (π : w478944 ℓ)
    (hB : Base T S) (hA : w668408 T π S) (ε : ℝ) (hε : 0 < ε) :
    w662836 S (fun m x => ‖π.arg m x‖ < ε) := by
  obtain ⟨η, hη, hB⟩ := hB
  have h1 : ∀ᶠ m in w947202, T m ^ (-η) < ε :=
    ((tendsto_rpow_neg_atTop hη).comp hT).eventually (gt_mem_nhds hε)
  have h2 : ∀ᶠ m in w947202, T m ^ (-(1 : ℝ)) < ε :=
    ((tendsto_rpow_neg_atTop one_pos).comp hT).eventually (gt_mem_nhds hε)
  have h3 : ∀ᶠ m in w947202, ‖π.lam m‖ < ε := by
    have := (Metric.tendsto_nhds.1 π.w378891) ε hε
    simpa [dist_zero_right] using this
  filter_upwards [h1, h2, h3, hB, hA 1] with m a b c d e x hx
  simp only [w478944.arg, Prod.norm_mk]
  exact max_lt c (max_lt (lt_of_le_of_lt (e x hx) b) (lt_of_le_of_lt (d x hx) a))

theorem w562483 {N ℓ : ℕ} (π : w478944 ℓ) (m : ℕ) (y v : X N ℓ) :
    ((0, 0, v.1) : π.W N) + w586976 π N v.2 (π.arg m y) =
      (0, fun j => π.v885041 m y.2 j * w396367 π v.2 j, v.1) := by
  ext <;> simp [w586976, w478944.arg]

theorem w822868 {N ℓ : ℕ} (π : w478944 ℓ) (Φ : π.W N → ℂ) (hΦ : AnalyticAt ℂ Φ 0) (v : X N ℓ) :
    AnalyticAt ℂ (fun w => fderiv ℂ Φ w (((0, 0, v.1) : π.W N) + w586976 π N v.2 w)) 0 :=
  (ContinuousLinearMap.analyticAt_bilinear (ContinuousLinearMap.id ℂ (π.W N →L[ℂ] ℂ)) _).comp
    (hΦ.fderiv.prod (analyticAt_const.add ((w586976 π N v.2).analyticAt 0)))

theorem w754744 : w211692.F.w855648 := by
  intro N ℓ T hT S f hB ⟨π, Φ, hA, hΦ, γ, hγ, w408410⟩ v
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_analyticAt ℂ Φ) 0 hΦ
  refine ⟨π, fun w => fderiv ℂ Φ w (((0, 0, v.1) : π.W N) + w586976 π N v.2 w), hA,
    w822868 π Φ hΦ v, γ, hγ, ?_⟩
  filter_upwards [w408410, w077567 T hT S π hB hA ε hε] with m hm hs x hx
  have hxV : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ Φ (π.arg m y) :=
    (w448607 π m).continuousAt.preimage_mem_nhds
      ((isOpen_analyticAt ℂ Φ).mem_nhds (hball (by simpa using hs x hx)))
  filter_upwards [(hm x hx).fderiv (𝕜 := ℂ), hxV] with y h1 h2
  obtain ⟨L, hL, w980278⟩ := w340120 π m y v
  have hg : HasFDerivAt (fun y => γ m * Φ (π.arg m y))
      (γ m • (fderiv ℂ Φ (π.arg m y)).comp L) y :=
    (h2.differentiableAt.hasFDerivAt.comp y hL).const_mul (γ m)
  rw [h1, hg.fderiv, w562483, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    w980278, smul_eq_mul]

end

end w211692.F.w075704
