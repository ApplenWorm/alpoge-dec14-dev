import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194.w253198
open w439130.w772194
variable {n : ℕ}

private def w714724 : v506607 (n + 1) →L[ℂ] v506607 n := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

private lemma w558479 : ⇑(w714724 : v506607 (n + 1) →L[ℂ] v506607 n) = Fin.tail := rfl

private lemma w426016 :
    ⇑((w714724 : v506607 (n + 1) →L[ℂ] v506607 n).restrictScalars ℝ) = Fin.tail := rfl

private lemma w069511 {m : ℕ} {k : WithTop ℕ∞} : ContDiff ℝ k (w142498 : v506607 m → ℝ) := by
  unfold w142498
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private lemma w766241 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : E → ℂ) (y v w : E) :
    w117638 g y (v + w) = w117638 g y v + w117638 g y w := by
  simp only [w117638, smul_add, map_add]; ring

private lemma w888775 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : E → ℂ) (y v : E) (c : ℂ) :
    w117638 g y (c • v) = (starRingEnd ℂ) c * w117638 g y v := by
  have h1 : c • v = c.re • v + c.im • (I • v) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have h2 : I • c • v = (-c.im) • v + c.re • (I • v) := by
    rw [← mul_smul]
    conv_lhs => rw [← Complex.re_add_im c]
    have : I * (↑c.re + ↑c.im * I) = ((-c.im : ℝ) : ℂ) + (c.re : ℂ) * I := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [this, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have hc : (starRingEnd ℂ) c = (c.re : ℂ) - (c.im : ℂ) * I := by
    apply Complex.ext <;> simp
  set D := fderiv ℝ g y
  have e1 : D (c • v) = c.re • D v + c.im • D (I • v) := by
    rw [h1, D.map_add, D.map_smul, D.map_smul]
  have e2 : D (I • c • v) = (-c.im) • D v + c.re • D (I • v) := by
    rw [h2, D.map_add, D.map_smul, D.map_smul]
  simp only [w117638]
  rw [e1, e2, hc]
  simp only [Complex.real_smul]
  push_cast
  linear_combination (↑c.im * D (I • v) / 2) * Complex.I_sq

private lemma w518322 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : E → ℂ) (y : E) :
    w117638 g y 0 = 0 := by
  simp [w117638]

private lemma w561385 {m : ℕ} (g : v506607 m → ℂ) (y v : v506607 m) :
    w117638 g y v = ∑ j, (starRingEnd ℂ) (v j) * w117638 g y (w984732 j) := by
  have w573381 : v = ∑ j, v j • w984732 j := by
    ext i; simp [w984732, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [w573381]
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp [w518322]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, w766241, w888775, ih]

private lemma w218401 {m : ℕ} (a b : Fin m → ℂ) :
    ‖∑ j, a j * b j‖ ^ 2 ≤ (∑ j, ‖a j‖ ^ 2) * ∑ j, ‖b j‖ ^ 2 := by
  calc ‖∑ j, a j * b j‖ ^ 2 ≤ (∑ j, ‖a j‖ * ‖b j‖) ^ 2 := by
        gcongr
        exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private lemma w247228 {m : ℕ} (g : v506607 m → ℂ) (y v : v506607 m) :
    ‖w117638 g y v‖ ^ 2 ≤ (w142498 fun j => w117638 g y (w984732 j)) * w142498 v := by
  rw [w561385]
  refine (w218401 _ _).trans (le_of_eq ?_)
  simp only [w142498, Complex.norm_conj]; ring


private lemma w645789 (l : ℝ) {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt (fun y => l * Real.log (1 + y)) (l * (1 / (1 + x))) x :=
  (((hasDerivAt_id' x).const_add 1).log hx.ne').const_mul l

private lemma w674151 (l : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    deriv (fun y => l * Real.log (1 + y)) x = l * (1 / (1 + x)) ∧
      deriv (deriv fun y => l * Real.log (1 + y)) x = l * (-1 / (1 + x) ^ 2) := by
  refine ⟨(w645789 l (by linarith)).deriv, ?_⟩
  have he : (deriv fun y => l * Real.log (1 + y)) =ᶠ[𝓝 x] fun y => l * (1 + y)⁻¹ := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < x by linarith)] with y hy
    rw [(w645789 l (by linarith [mem_Ioi.mp hy])).deriv, one_div]
  rw [he.deriv_eq]
  have h := (((hasDerivAt_id' x).const_add 1).inv (by linarith : (1 : ℝ) + x ≠ 0)).const_mul l
  exact h.deriv

private lemma w417159 (hL : w566298) {l : ℝ} (hl : 0 < l) (q v : v506607 (n + 1)) :
    l * w142498 (Fin.tail v) / (1 + w142498 (Fin.tail q)) ^ 2 ≤
      w292380 (fun q => l * Real.log (1 + w142498 (Fin.tail q))) q v := by
  obtain ⟨-, h2, h3, h4⟩ := hL
  have hN : 0 ≤ w142498 (Fin.tail q) := Finset.sum_nonneg fun _ _ => by positivity
  have hV : 0 ≤ w142498 (Fin.tail v) := Finset.sum_nonneg fun _ _ => by positivity
  have w414207 : ContDiff ℝ 2 (fun q : v506607 (n + 1) => w142498 (Fin.tail q)) :=
    w069511.comp (w714724.restrictScalars ℝ).contDiff
  have w052155 : w292380 (fun q : v506607 (n + 1) => w142498 (Fin.tail q)) q v = w142498 (Fin.tail v) := by
    have han : AnalyticAt ℂ (Fin.tail : v506607 (n + 1) → v506607 n) q := by
      rw [← w558479]; exact w714724.analyticAt q
    have := h2 (v506607 (n + 1)) (v506607 n) w142498 Fin.tail q v w069511.contDiffAt han
    rw [show (fun q : v506607 (n + 1) => w142498 (Fin.tail q)) = w142498 ∘ Fin.tail from rfl, this]
    rw [show fderiv ℂ (Fin.tail : v506607 (n + 1) → v506607 n) q = w714724 by
      rw [← w558479]; exact w714724.fderiv]
    exact (h4 n _ _).1
  have w450383 : v809484 (fun z : v506607 (n + 1) => ((w142498 (Fin.tail z) : ℝ) : ℂ)) q v = star (Fin.tail q) ⬝ᵥ Fin.tail v := by
    have hG : DifferentiableAt ℝ (fun z : v506607 n => (w142498 z : ℂ)) (Fin.tail q) :=
      Complex.ofRealCLM.differentiableAt.comp _ (w069511 (k := 1)).differentiable_one.differentiableAt
    have hfd := fderiv_comp q hG ((w714724.restrictScalars ℝ).differentiableAt)
    rw [show fderiv ℝ (Fin.tail : v506607 (n + 1) → v506607 n) q = w714724.restrictScalars ℝ by
      rw [← w426016]; exact (w714724.restrictScalars ℝ).fderiv] at hfd
    have := (h4 n (Fin.tail q) (Fin.tail v)).2
    simp only [v809484] at this ⊢
    erw [hfd]
    exact this
  have w827054 : ContDiffAt ℝ 2 (fun x => l * Real.log (1 + x)) (w142498 (Fin.tail q)) :=
    contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_id).log (by positivity))
  have hχ := h3 (v506607 (n + 1)) (fun x => l * Real.log (1 + x)) (fun q => w142498 (Fin.tail q)) q v
    w414207.contDiffAt w827054
  obtain ⟨w110546, w469865⟩ := w674151 l hN
  rw [show (fun q : v506607 (n + 1) => l * Real.log (1 + w142498 (Fin.tail q))) =
    (fun x => l * Real.log (1 + x)) ∘ (fun q => w142498 (Fin.tail q)) from rfl, hχ, w052155, w450383, w110546, w469865]
  have hP : ‖star (Fin.tail q) ⬝ᵥ Fin.tail v‖ ^ 2 ≤ w142498 (Fin.tail q) * w142498 (Fin.tail v) := by
    have := w218401 (fun i => star (Fin.tail q i)) (Fin.tail v)
    simpa [dotProduct, w142498, norm_star] using this
  set N := w142498 (Fin.tail q)
  set V := w142498 (Fin.tail v)
  set P := ‖star (Fin.tail q) ⬝ᵥ Fin.tail v‖ ^ 2
  have key : l * (1 / (1 + N)) * V + l * (-1 / (1 + N) ^ 2) * P - l * V / (1 + N) ^ 2 =
      l * (N * V - P) / (1 + N) ^ 2 := by
    field_simp; ring
  have : 0 ≤ l * (N * V - P) / (1 + N) ^ 2 :=
    div_nonneg (mul_nonneg hl.le (sub_nonneg.2 hP)) (by positivity)
  linarith

private lemma w568532 : Continuous (Fin.tail : v506607 (n + 1) → v506607 n) := by
  rw [← w558479]; exact w714724.continuous

private lemma w227142 {g : v506607 n → ℂ} {q : v506607 (n + 1)} (hg : DifferentiableAt ℝ g (Fin.tail q))
    (v : v506607 (n + 1)) : w117638 (fun q => g (Fin.tail q)) q v = w117638 g (Fin.tail q) (Fin.tail v) := by
  have hfd := fderiv_comp q hg ((w714724.restrictScalars ℝ).differentiableAt)
  rw [show fderiv ℝ (Fin.tail : v506607 (n + 1) → v506607 n) q = w714724.restrictScalars ℝ by
    rw [← w426016]; exact (w714724.restrictScalars ℝ).fderiv] at hfd
  simp only [w117638]
  erw [hfd]
  rfl

theorem w325749 (hL : w566298) {Ω : Set (v506607 (n + 1))} (w976298 : IsOpen Ω) {root : v506607 (n + 1) → ℂ}
    (w432456 : ContinuousOn root Ω) {U : Set (v506607 n)} (hUo : IsOpen U) {t : v506607 n → ℂ} (ht : ContinuousOn t U)
    (heq : ∀ q ∈ Ω, Fin.tail q ∈ U → root q = t (Fin.tail q) → ∀ᶠ q' in 𝓝 q, root q' = t (Fin.tail q'))
    {y₀ : v506607 n} {r : ℝ} (hU : closedBall y₀ r ⊆ U) {g : v506607 n → ℂ} (hg : w553128 (ball y₀ r) g) {l : ℝ}
    (hl : 0 < l) :
    w557413 Ω ({q : v506607 (n + 1) | Fin.tail q ∈ U ∧ root q = t (Fin.tail q)}.indicator fun q => g (Fin.tail q))
      ({q : v506607 (n + 1) | Fin.tail q ∈ U ∧ root q = t (Fin.tail q)}.indicator fun q =>
        (1 + w142498 (Fin.tail q)) ^ 2 / l * w142498 fun j => w117638 g (Fin.tail q) (w984732 j))
      fun q => l * Real.log (1 + w142498 (Fin.tail q)) := by
  have w783857 : ContDiff ℝ ∞ g := hg.1
  have w082701 : tsupport g ⊆ closedBall y₀ r := hg.2.2.trans ball_subset_closedBall
  have hg0 : ∀ ξ, ξ ∉ closedBall y₀ r → g ξ = 0 := fun ξ hξ =>
    image_eq_zero_of_notMem_tsupport fun h => hξ (w082701 h)
  have w380909 : ∀ ξ, ξ ∉ closedBall y₀ r → ∀ v, w117638 g ξ v = 0 := by
    intro ξ hξ v
    have : fderiv ℝ g ξ = 0 := by
      by_contra h
      exact hξ (w082701 (support_fderiv_subset ℝ h))
    simp [w117638, this]
  set S : Set (v506607 (n + 1)) := {q | Fin.tail q ∈ U ∧ root q = t (Fin.tail q)} with w677583
  set k : v506607 n → ℝ := fun ξ => (1 + w142498 ξ) ^ 2 / l * w142498 fun j => w117638 g ξ (w984732 j) with hk
  have w532320 : ∀ ξ, ξ ∉ closedBall y₀ r → k ξ = 0 := by
    intro ξ hξ; simp [hk, w380909 ξ hξ, w142498]
  have w035842 : ∀ m : ℕ, Continuous (w142498 : v506607 m → ℝ) := fun m => (w069511 (k := 0)).continuous
  have w860707 : Continuous k := by
    have hD : ∀ j, Continuous fun ξ => w117638 g ξ (w984732 j) := by
      intro j
      have hfc := w783857.continuous_fderiv (by simp)
      simp only [w117638]
      fun_prop
    have hN : Continuous fun ξ => w142498 fun j => w117638 g ξ (w984732 j) := by
      simp only [w142498]; fun_prop
    simp only [hk]
    exact (((continuous_const.add (w035842 n)).pow 2).div_const l).mul hN
  have hloc : ∀ q ∈ Ω,
      ((S.indicator fun q => g (Fin.tail q)) =ᶠ[𝓝 q] (fun q => g (Fin.tail q)) ∧
        (S.indicator fun q => k (Fin.tail q)) =ᶠ[𝓝 q] (fun q => k (Fin.tail q))) ∨
      ((S.indicator fun q => g (Fin.tail q)) =ᶠ[𝓝 q] 0 ∧ (S.indicator fun q => k (Fin.tail q)) =ᶠ[𝓝 q] 0) := by
    intro q hq
    by_cases w569101 : q ∈ S
    · left
      have w000881 : ∀ᶠ q' in 𝓝 q, q' ∈ S := by
        filter_upwards [heq q hq w569101.1 w569101.2,
          w568532.continuousAt.preimage_mem_nhds (hUo.mem_nhds w569101.1)] with q' h1 h2
        exact ⟨h2, h1⟩
      constructor <;> filter_upwards [w000881] with q' hq' <;> simp [Set.indicator_of_mem hq']
    · right
      by_cases w908310 : Fin.tail q ∈ U
      · have w713276 : root q ≠ t (Fin.tail q) := fun h => w569101 ⟨w908310, h⟩
        have hc : ContinuousAt (fun q' => root q' - t (Fin.tail q')) q :=
          (w432456.continuousAt (w976298.mem_nhds hq)).sub
            ((ht.continuousAt (hUo.mem_nhds w908310)).comp w568532.continuousAt)
        have w000881 : ∀ᶠ q' in 𝓝 q, q' ∉ S := by
          filter_upwards [hc.eventually_ne (sub_ne_zero.2 w713276)] with q' h hS'
          exact h (sub_eq_zero.2 hS'.2)
        constructor <;> filter_upwards [w000881] with q' hq' <;> simp [Set.indicator_of_notMem hq']
      · have w713750 : Fin.tail q ∉ closedBall y₀ r := fun h => w908310 (hU h)
        have w000881 : ∀ᶠ q' in 𝓝 q, (Fin.tail q' : v506607 n) ∉ closedBall y₀ r :=
          w568532.continuousAt.preimage_mem_nhds (isClosed_closedBall.isOpen_compl.mem_nhds w713750)
        constructor <;> filter_upwards [w000881] with q' hq' <;>
          by_cases h : q' ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h, hg0 _ hq', w532320 _ hq']
  have hgt : ContDiff ℝ ∞ fun q : v506607 (n + 1) => g (Fin.tail q) :=
    w783857.comp (w714724.restrictScalars ℝ).contDiff
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases hloc q hq with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact (hgt.contDiffAt.congr_of_eventuallyEq h1).contDiffWithinAt
    · exact (contDiff_const.contDiffAt.congr_of_eventuallyEq h1).contDiffWithinAt
  · refine ContDiff.contDiffOn ?_
    refine contDiff_const.mul (ContDiff.log (contDiff_const.add
      (w069511.comp (w714724.restrictScalars ℝ).contDiff)) fun q => ?_)
    have : 0 ≤ w142498 (Fin.tail q) := Finset.sum_nonneg fun _ _ => by positivity
    change 1 + w142498 (Fin.tail q) ≠ 0
    positivity
  · intro q hq
    rcases hloc q hq with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact ((w860707.comp w568532).continuousAt.congr_of_eventuallyEq h2).continuousWithinAt
    · exact (continuous_const.continuousAt.congr_of_eventuallyEq h2).continuousWithinAt
  · intro q hq
    have hN : 0 ≤ w142498 (Fin.tail q) := Finset.sum_nonneg fun _ _ => by positivity
    have w649193 : 0 ≤ k (Fin.tail q) := by
      simp only [hk]
      exact mul_nonneg (div_nonneg (by positivity) hl.le) (Finset.sum_nonneg fun _ _ => by positivity)
    refine ⟨Set.indicator_nonneg (fun q' _ => ?_) q, fun v => ⟨?_, ?_⟩⟩
    · have : 0 ≤ w142498 (Fin.tail q') := Finset.sum_nonneg fun _ _ => by positivity
      exact mul_nonneg (div_nonneg (by positivity) hl.le) (Finset.sum_nonneg fun _ _ => by positivity)
    · have hV : 0 ≤ w142498 (Fin.tail v) := Finset.sum_nonneg fun _ _ => by positivity
      exact le_trans (by positivity) (w417159 hL hl q v)
    · rcases hloc q hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hd : w117638 (S.indicator fun q => g (Fin.tail q)) q v = w117638 g (Fin.tail q) (Fin.tail v) := by
          rw [← w227142 (w783857.differentiable (by simp)).differentiableAt v]
          simp only [w117638, h1.fderiv_eq]
        rw [hd, h2.eq_of_nhds]
        refine (w247228 g (Fin.tail q) (Fin.tail v)).trans ?_
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (w417159 hL hl q v) w649193)
        simp only [hk]
        field_simp
      · have hd : w117638 (S.indicator fun q => g (Fin.tail q)) q v = 0 := by
          simp only [w117638, h1.fderiv_eq]; simp
        rw [hd, h2.eq_of_nhds]
        simp

end w439130.w772194.w253198
