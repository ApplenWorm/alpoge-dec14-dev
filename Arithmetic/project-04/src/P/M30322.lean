import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194.w581459

variable {n : ℕ}

private lemma w803128 {β : Type} [Zero β] [TopologicalSpace β] {f : v506607 n → β} {x : v506607 n}
    (hx : x ∉ tsupport f) : f x = 0 :=
  (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds

private lemma w417242 {U : Set (v506607 n)} {ψ φ : v506607 n → ℝ} (hU : IsOpen U)
    (hψ : Continuous ψ) (hφ : ContinuousOn φ U) (hs : tsupport ψ ⊆ U) :
    Continuous (fun x => ψ x * φ x) :=
  ContinuousOn.continuous_of_tsupport_subset (hψ.continuousOn.mul hφ) hU
    ((tsupport_mul_subset_left).trans hs)

private lemma w738299 {f g : v506607 n → ℝ} (hg : HasCompactSupport g)
    (h : Function.support f ⊆ tsupport g) : HasCompactSupport f :=
  IsCompact.of_isClosed_subset hg (isClosed_tsupport f) (closure_minimal h (isClosed_tsupport g))

private lemma w645971 {U : Set (v506607 n)} {ψ φ : v506607 n → ℝ} (hU : IsOpen U)
    (hψ : Continuous ψ) (w363611 : HasCompactSupport ψ) (hφ : ContinuousOn φ U) (hs : tsupport ψ ⊆ U) :
    Integrable (fun x => ψ x * φ x) :=
  (w417242 hU hψ hφ hs).integrable_of_hasCompactSupport w363611.mul_right

private lemma w091100 {χ v : v506607 n → ℝ} {U : Set (v506607 n)} (hU : IsOpen U)
    (hχ : ContDiff ℝ 2 χ) (w298630 : HasCompactSupport χ) (hsU : tsupport χ ⊆ U)
    (w573381 : ContDiffOn ℝ 2 v U) (u : v506607 n) :
    ∫ x, χ x * fderiv ℝ (fderiv ℝ v) x u u = ∫ x, fderiv ℝ (fderiv ℝ χ) x u u * v x := by
  have hv1 : ContDiffOn ℝ 1 (fderiv ℝ v) U := w573381.fderiv_of_isOpen hU (by norm_num)
  have w291978 : ContinuousOn (fderiv ℝ (fderiv ℝ v)) U :=
    (hv1.fderiv_of_isOpen hU (by norm_num) : ContDiffOn ℝ 0 _ U).continuousOn
  have w672845 : ∀ x ∈ U, DifferentiableAt ℝ v x := fun x hx =>
    (w573381.differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx)
  have w782505 : ∀ x ∈ U, HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) x) x := fun x hx =>
    ((hv1.differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  set g₁ : v506607 n → ℝ := fun x => fderiv ℝ v x u with hg₁
  have w798130 : ∀ x ∈ U, HasFDerivAt g₁
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ v) x)) x := fun x hx =>
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x (w782505 x hx)
  have w771618 : ∀ x ∈ U, fderiv ℝ g₁ x u = fderiv ℝ (fderiv ℝ v) x u u := fun x hx => by
    rw [(w798130 x hx).fderiv]; rfl
  have w326154 : ContinuousOn g₁ U :=
    ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp_continuousOn hv1.continuousOn)
  have w785407 : ContinuousOn (fun x => fderiv ℝ g₁ x u) U := by
    have : ContinuousOn (fun x => fderiv ℝ (fderiv ℝ v) x u u) U :=
      ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
        (ContinuousLinearMap.apply ℝ (v506607 n →L[ℝ] ℝ) u).continuous).comp_continuousOn w291978
    exact this.congr fun x hx => w771618 x hx
  have w366450 : ContDiff ℝ 1 (fderiv ℝ χ) := hχ.fderiv_right (by norm_num)
  have w376265 : ∀ x, DifferentiableAt ℝ χ x := fun x => (hχ.differentiable (by norm_num)) x
  set f₂ : v506607 n → ℝ := fun x => fderiv ℝ χ x u with hf₂
  have w219201 : ∀ x, HasFDerivAt f₂
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ χ) x)) x := fun x =>
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x
      ((w366450.differentiable (by norm_num)) x).hasFDerivAt
  have hf₂' : ∀ x, fderiv ℝ f₂ x u = fderiv ℝ (fderiv ℝ χ) x u u := fun x => by
    rw [(w219201 x).fderiv]; rfl
  have w375957 : Continuous f₂ :=
    (ContinuousLinearMap.apply ℝ ℝ u).continuous.comp w366450.continuous
  have w337868 : Continuous (fun x => fderiv ℝ (fderiv ℝ χ) x u u) :=
    ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
      (ContinuousLinearMap.apply ℝ (v506607 n →L[ℝ] ℝ) u).continuous).comp
      ((hχ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num))
  have w923088 : Function.support f₂ ⊆ tsupport χ := by
    intro x hx
    by_contra h
    apply hx
    have : fderiv ℝ χ x = 0 := w803128 (fun h' => h (tsupport_fderiv_subset ℝ h'))
    simp [hf₂, this]
  have w684970 : tsupport f₂ ⊆ tsupport χ := closure_minimal w923088 (isClosed_tsupport χ)
  have w784330 : HasCompactSupport f₂ := w738299 w298630 w923088
  have w094060 : Function.support (fun x => fderiv ℝ (fderiv ℝ χ) x u u) ⊆ tsupport χ := by
    intro x hx
    by_contra h
    apply hx
    have : fderiv ℝ (fderiv ℝ χ) x = 0 := w803128
      (fun h' => h (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h')))
    simp [this]
  have w523562 : HasCompactSupport (fun x => fderiv ℝ (fderiv ℝ χ) x u u) :=
    w738299 w298630 w094060
  have w638448 : tsupport (fun x => fderiv ℝ (fderiv ℝ χ) x u u) ⊆ tsupport χ :=
    closure_minimal w094060 (isClosed_tsupport χ)
  have hvc : ContinuousOn v U := w573381.continuousOn
  have w660815 : ContinuousOn (fun x => fderiv ℝ v x u) U := w326154
  have w586911 : ∫ x, χ x * fderiv ℝ g₁ x u = -∫ x, fderiv ℝ χ x u * g₁ x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (w645971 hU w375957 w784330 w326154 (w684970.trans hsU))
      (w645971 hU hχ.continuous w298630 w785407 hsU)
      (w645971 hU hχ.continuous w298630 w326154 hsU)
      (fun x _ => w376265 x)
      (fun x hx => (w798130 x (hsU hx)).differentiableAt)
  have w651658 : ∫ x, f₂ x * fderiv ℝ v x u = -∫ x, fderiv ℝ f₂ x u * v x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (by
        have := w645971 hU w337868 w523562 hvc (w638448.trans hsU)
        exact this.congr (Eventually.of_forall fun x => by simp only [hf₂' x]))
      (w645971 hU w375957 w784330 w660815 (w684970.trans hsU))
      (w645971 hU w375957 w784330 hvc (w684970.trans hsU))
      (fun x _ => (w219201 x).differentiableAt)
      (fun x hx => w672845 x (hsU (w684970 hx)))
  have lhs : ∫ x, χ x * fderiv ℝ (fderiv ℝ v) x u u = ∫ x, χ x * fderiv ℝ g₁ x u := by
    congr 1; funext x
    by_cases hx : x ∈ U
    · rw [w771618 x hx]
    · have : χ x = 0 := w803128 (fun h => hx (hsU h))
      simp [this]
  rw [lhs, w586911]
  change -∫ x, f₂ x * fderiv ℝ v x u = _
  rw [w651658, neg_neg]
  congr 1; funext x; rw [hf₂' x]

theorem w082178 {n : ℕ} (y₀ : v506607 n) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂) :
    ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ (b : ℝ) (v : v506607 n → ℝ), (∀ y ∈ ball y₀ r₂, ContDiffAt ℝ 2 v y) →
      (∀ y ∈ ball y₀ r₂, |v y| ≤ b) → (∀ y ∈ ball y₀ r₂, 0 ≤ w665217 v y) →
        ∫⁻ y in ball y₀ r₁, ENNReal.ofReal (w665217 v y) ≤ ENNReal.ofReal b * C := by
  let χ : ContDiffBump y₀ := ⟨r₁, (r₁ + r₂) / 2, h₁, by linarith⟩
  have hχ : ContDiff ℝ 2 χ := χ.contDiff
  have w298630 : HasCompactSupport χ := χ.hasCompactSupport
  set U : Set (v506607 n) := ball y₀ r₂ with w119769
  have hU : IsOpen U := isOpen_ball
  have hsU : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]; exact closedBall_subset_ball (by simp [χ]; linarith)
  set Q : (v506607 n → ℝ) → v506607 n → v506607 n → ℝ := fun f x u => fderiv ℝ (fderiv ℝ f) x u u with hQ
  have w592256 : ∀ (f : v506607 n → ℝ) x, w665217 f x = ∑ j, (Q f x (w984732 j) + Q f x (I • w984732 j)) / 4 := by
    intro f x; rfl
  set T : v506607 n → ℝ := w665217 χ with hT
  have w827054 : Continuous (fderiv ℝ (fderiv ℝ χ)) :=
    (hχ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have w079554 : ∀ u, Continuous (fun x => Q χ x u) := fun u =>
    ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
      (ContinuousLinearMap.apply ℝ (v506607 n →L[ℝ] ℝ) u).continuous).comp w827054
  have w236722 : Continuous T := by
    have : T = fun x => ∑ j, (Q χ x (w984732 j) + Q χ x (I • w984732 j)) / 4 := funext fun x => w592256 χ x
    rw [this]
    exact continuous_finsetSum _ fun j _ => ((w079554 _).add (w079554 _)).div_const _
  have w404670 : ∀ x, x ∉ tsupport χ → T x = 0 := by
    intro x hx
    have : fderiv ℝ (fderiv ℝ χ) x = 0 := w803128
      (fun h' => hx (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h')))
    rw [hT, w592256]; simp [hQ, this]
  have hTs : Function.support T ⊆ tsupport χ := fun x hx => by
    by_contra h; exact hx (w404670 x h)
  have w039511 : HasCompactSupport T := w738299 w298630 hTs
  have w369826 : tsupport T ⊆ U := (closure_minimal hTs (isClosed_tsupport χ)).trans hsU
  refine ⟨ENNReal.ofReal (∫ x, |T x|), ENNReal.ofReal_ne_top, ?_⟩
  intro b v w573381 hb hnn
  have w055743 : 0 ≤ b := (abs_nonneg _).trans (hb y₀ (mem_ball_self (h₁.trans h₁₂)))
  have hvU : ContDiffOn ℝ 2 v U := fun x hx => (w573381 x hx).contDiffWithinAt
  have hvc : ContinuousOn v U := hvU.continuousOn
  have w715335 : ∀ u, ContinuousOn (fun x => Q v x u) U := fun u => by
    have hv1 : ContDiffOn ℝ 1 (fderiv ℝ v) U := hvU.fderiv_of_isOpen hU (by norm_num)
    have w291978 : ContinuousOn (fderiv ℝ (fderiv ℝ v)) U :=
      (hv1.fderiv_of_isOpen hU (by norm_num) : ContDiffOn ℝ 0 _ U).continuousOn
    exact ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
      (ContinuousLinearMap.apply ℝ (v506607 n →L[ℝ] ℝ) u).continuous).comp_continuousOn w291978
  have w522375 : ∀ u, Integrable (fun x => χ x * Q v x u) := fun u =>
    w645971 hU hχ.continuous w298630 (w715335 u) hsU
  have w248352 : ∀ u, Integrable (fun x => Q χ x u * v x) := fun u => by
    have w905690 : Function.support (fun x => Q χ x u) ⊆ tsupport χ := by
      intro x hx
      by_contra h
      apply hx
      have : fderiv ℝ (fderiv ℝ χ) x = 0 := w803128
        (fun h' => h (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h')))
      simp [hQ, this]
    exact w645971 hU (w079554 u) (w738299 w298630 w905690) hvc
      ((closure_minimal w905690 (isClosed_tsupport χ)).trans hsU)
  have w182245 : ∀ u, ∫ x, χ x * Q v x u = ∫ x, Q χ x u * v x := fun u =>
    w091100 hU hχ w298630 hsU hvU u
  have w204890 : (fun x => χ x * w665217 v x) =
      fun x => ∑ j, (χ x * Q v x (w984732 j) + χ x * Q v x (I • w984732 j)) / 4 := by
    funext x; rw [w592256, Finset.mul_sum]; congr 1; funext j; ring
  have w066149 : (fun x => T x * v x) =
      fun x => ∑ j, (Q χ x (w984732 j) * v x + Q χ x (I • w984732 j) * v x) / 4 := by
    funext x; rw [hT, w592256, Finset.sum_mul]; congr 1; funext j; ring
  have hint : Integrable (fun x => χ x * w665217 v x) := by
    rw [w204890]
    exact integrable_finsetSum _ fun j _ => ((w522375 _).add (w522375 _)).div_const _
  have w469495 : Integrable (fun x => T x * v x) := by
    rw [w066149]
    exact integrable_finsetSum _ fun j _ => ((w248352 _).add (w248352 _)).div_const _
  have heq : ∫ x, χ x * w665217 v x = ∫ x, T x * v x := by
    have w674330 : ∀ j ∈ (Finset.univ : Finset (Fin n)), Integrable
        (fun x => (χ x * Q v x (w984732 j) + χ x * Q v x (I • w984732 j)) / 4) :=
      fun j _ => ((w522375 _).add (w522375 _)).div_const _
    have w399631 : ∀ j ∈ (Finset.univ : Finset (Fin n)), Integrable
        (fun x => (Q χ x (w984732 j) * v x + Q χ x (I • w984732 j) * v x) / 4) :=
      fun j _ => ((w248352 _).add (w248352 _)).div_const _
    rw [w204890, w066149, integral_finsetSum _ w674330, integral_finsetSum _ w399631]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_div, integral_div, integral_add (w522375 _) (w522375 _),
      integral_add (w248352 _) (w248352 _), w182245, w182245]
  have hnn' : ∀ x, 0 ≤ χ x * w665217 v x := by
    intro x
    by_cases hx : x ∈ U
    · exact mul_nonneg (χ.nonneg' x) (hnn x hx)
    · have : χ x = 0 := w803128 (fun h => hx (hsU h))
      simp [this]
  have hbound : ∫ x, T x * v x ≤ ∫ x, |T x| * b := by
    refine integral_mono w469495 ((w236722.abs.integrable_of_hasCompactSupport w039511.abs).mul_const b) ?_
    intro x
    by_cases hx : x ∈ U
    · calc T x * v x ≤ |T x * v x| := le_abs_self _
        _ = |T x| * |v x| := abs_mul _ _
        _ ≤ |T x| * b := mul_le_mul_of_nonneg_left (hb x hx) (abs_nonneg _)
    · have : T x = 0 := w404670 x (fun h => hx (hsU h))
      simp [this]
  calc ∫⁻ y in ball y₀ r₁, ENNReal.ofReal (w665217 v y)
      = ∫⁻ y in ball y₀ r₁, ENNReal.ofReal (χ y * w665217 v y) := by
        refine setLIntegral_congr_fun measurableSet_ball fun y hy => ?_
        rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
    _ ≤ ∫⁻ y, ENNReal.ofReal (χ y * w665217 v y) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ y, χ y * w665217 v y) :=
        (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn')).symm
    _ ≤ ENNReal.ofReal (∫ x, |T x| * b) := by rw [heq]; exact ENNReal.ofReal_le_ofReal hbound
    _ = ENNReal.ofReal b * ENNReal.ofReal (∫ x, |T x|) := by
        rw [integral_mul_const, mul_comm, ENNReal.ofReal_mul w055743]

end w439130.w772194.w581459
