import Mathlib
import P.M17692
import P.M80857
set_option autoImplicit false

noncomputable section
namespace w810138
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem w773819 {r : ℝ} (hr : 0 < r) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    ‖(r : ℂ) * t‖ < r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have : ‖t‖ < 1 := by simpa using ht
  nlinarith [norm_nonneg t]

private theorem w002377 {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {t : ℂ}
    (ht : t ∈ Metric.ball (0 : ℂ) 1) : (r : ℂ) * t ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  exact (w773819 hr ht).trans_le hr1

private theorem w176135 {κ : Type} {f : ℂ → κ → ℂ} (hf : w750543 f) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    w750543 fun t => f ((r : ℂ) * t) := by
  intro i
  exact (hf i).comp ((differentiable_id.const_mul (r : ℂ)).differentiableOn)
    (fun t ht => w002377 hr hr1 ht)

private theorem w069856 {κ : Type} {n : ℕ} {f : ℂ → κ → ℂ} (hf : w890648 n f) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) : w890648 n fun t => f ((r : ℂ) * t) := by
  intro j
  obtain ⟨P, hP, h⟩ := hf j
  exact ⟨P, hP, fun t ht => h _ (w002377 hr hr1 ht)⟩

private theorem w595993 {τ : ℂ → w300491 g} (hτ : w676963 τ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    w676963 fun t => τ ((r : ℂ) * t) := by
  obtain ⟨w938110, hs, t₁, ht₁, w713276⟩ := hτ
  refine ⟨w176135 (f := w536605 τ) w938110 hr hr1, fun t ht => hs _ (w002377 hr hr1 ht), ?_⟩
  by_contra hc
  push Not at hc
  apply w713276
  ext a b
  have han : AnalyticOnNhd ℂ (fun t => τ t a b) (Metric.ball 0 1) :=
    (w938110 (a, b)).analyticOnNhd Metric.isOpen_ball
  have w000881 : (fun t => τ t a b) =ᶠ[nhds 0] fun _ => τ 0 a b := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with t ht
    have hmem : (r : ℂ)⁻¹ * t ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
      rw [mem_ball_zero_iff] at ht
      rw [inv_mul_lt_iff₀ hr, mul_one]
      exact ht
    have := hc _ hmem
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hr.ne'), one_mul, mul_zero] at this
    rw [this]
  exact han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self one_pos) w000881 ht₁

private theorem w738642 {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))}
    (hb : Base g M c 𝒯) {τ : ℂ → w300491 g} (hτ : w750543 (w536605 τ))
    (hs : ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ w499241 g) (i : w529675 g M) :
    DifferentiableOn ℂ (fun t => w814753 M (τ t) i) (Metric.ball 0 1) := by
  have h1 : DifferentiableOn ℂ (fun t => (fun a b => τ t a b : Fin g → Fin g → ℂ)) (Metric.ball 0 1) :=
    differentiableOn_pi.2 fun a => differentiableOn_pi.2 fun b => hτ (a, b)
  exact (hb.w499379 i).comp h1 (fun t ht => hs t ht)

private theorem w685484 {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))}
    (hb : Base g M c 𝒯) {τ : ℂ → w300491 g} (hτ : w750543 (w536605 τ))
    (hs : ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ w499241 g) {f : w300491 g → ℂ} (hf : f ∈ F.w357546 (w814753 M)) :
    DifferentiableOn ℂ (fun t => f (τ t)) (Metric.ball 0 1) := by
  obtain ⟨k, P, -, -, rfl⟩ := hf
  have hφ := w738642 hb hτ hs
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (hφ i)

private theorem w458348 {f₁ f₂ : ℂ → ℂ}
    (h₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1)) (h₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1))
    (h : ∀ t ∈ Metric.ball (0 : ℂ) 1, f₁ t * f₂ t = 0) :
    (∀ t ∈ Metric.ball (0 : ℂ) 1, f₁ t = 0) ∨ ∀ t ∈ Metric.ball (0 : ℂ) 1, f₂ t = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨t₁, ht₁, hf₁⟩, t₂, ht₂, hf₂⟩ := hc
  have ha₁ := h₁.analyticOnNhd Metric.isOpen_ball
  have ha₂ := h₂.analyticOnNhd Metric.isOpen_ball
  have w000881 : f₂ =ᶠ[nhds t₁] 0 := by
    filter_upwards [(ha₁ t₁ ht₁).continuousAt.eventually_ne hf₁, Metric.isOpen_ball.mem_nhds ht₁]
      with t ht ht'
    exact (mul_eq_zero.1 (h t ht')).resolve_left ht
  exact hf₂ (ha₂.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    ht₁ w000881 ht₂)

private theorem w607484 (Γ : Subgroup (w467740 g)) (p : w300491 g) : (w059429 Γ {p}).Countable := by
  have : Countable (v460876 g ℤ) := inferInstanceAs (Countable (w613553 g → w613553 g → ℤ))
  refine (Set.countable_range fun γ : w467740 g => v089970 γ.1 p).mono ?_
  rintro _ ⟨γ, -, _, rfl, rfl⟩
  exact ⟨γ, rfl⟩

private theorem w975083 {τ : ℂ → w300491 g} (hτ : w676963 τ) :
    ¬ (τ '' Metric.ball 0 1).Countable := by
  obtain ⟨w938110, -, t₁, ht₁, w713276⟩ := hτ
  obtain ⟨a, b, hab⟩ : ∃ a b, τ t₁ a b ≠ τ 0 a b := by
    by_contra h
    push Not at h
    exact w713276 (Matrix.ext h)
  intro w725415
  set φ : ℂ → ℝ := fun t => ‖τ t a b - τ 0 a b‖ with hφ
  have hcont : ContinuousOn φ (Metric.ball 0 1) :=
    (((w938110 (a, b)).continuousOn).sub continuousOn_const).norm
  have hconn : IsPreconnected (φ '' Metric.ball 0 1) :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image _ hcont
  have hc' : (φ '' Metric.ball 0 1).Countable := by
    have : φ '' Metric.ball 0 1 = (fun x : w300491 g => ‖x a b - τ 0 a b‖) '' (τ '' Metric.ball 0 1) := by
      rw [Set.image_image]
    rw [this]
    exact w725415.image _
  have hpos : 0 < φ t₁ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  have w581741 : Set.Icc 0 (φ t₁) ⊆ φ '' Metric.ball 0 1 :=
    hconn.Icc_subset ⟨0, Metric.mem_ball_self one_pos, by simp [hφ]⟩ ⟨t₁, ht₁, rfl⟩
  have h0 := MeasureTheory.measure_mono_null w581741 (hc'.measure_zero MeasureTheory.volume)
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h0
  linarith

private theorem w867349 {M : ℕ} {Y Z : Set (w300491 g)} (w512847 : F.v556251 (w499241 g) (F.w357546 (w814753 M)) Z)
    (w079372 : Y ⊆ Z) :
    {x ∈ w499241 g | ∀ f ∈ F.w357546 (w814753 M), (∀ y ∈ Y, f y = 0) → f x = 0} ⊆ Z := by
  obtain ⟨T, hT, rfl⟩ := w512847
  intro x hx
  exact ⟨hx.1, fun f hf => hx.2 f (hT hf) fun y hy => (w079372 hy).2 f hf⟩

end w810138

theorem w810138.w231670.w627697 : w810138.v972529 → w810138.w973823 → w810138.w753698 → w810138.v011509 → w810138.v824674 → w810138.w773193 → w810138.F.v575289 → w810138.F.v952115 → w810138.F.w738794 → w810138.F.w966260 → w810138.w321718 → w810138.v999912 → w810138.w074002 := by
  intro hL2 _ w624923 hA2 w409611 w673981 hK1 hK2 w205450 hN1 w155431 w857782 g M 𝒯 w716499 w001722 V 𝔥 N v τ w hV w691869 hw hw1 hw0
    w424751 hadm w424745 hτ
  have w747184 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hps : τ 0 ∈ w810138.w499241 g := w691869.2.1 0 w747184
  obtain ⟨c, c', η, -, -, -, -, -, hbase⟩ := w716499.2.2
  have hA := hA2 g M 𝒯 w716499
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 (hA.2.2.2.1 (τ 0) hps)
  have hcont : ContinuousAt (fun t => w810138.w814753 M (τ t) c₀) 0 :=
    ((w810138.w738642 hbase w691869.1 w691869.2.1 c₀).differentiableAt
      (Metric.isOpen_ball.mem_nhds w747184)).continuousAt
  obtain ⟨ε, hε, w713382⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually_ne hc₀)
  set r : ℝ := min ε 1 with w125413
  have hr : 0 < r := lt_min hε one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  set τ₁ : ℂ → w810138.w300491 g := fun t => τ ((r : ℂ) * t) with hτ₁
  set w₁ : ℂ → w810138.w662671 g ℂ := fun t => w ((r : ℂ) * t) with hw₁
  have hmem : ∀ t ∈ Metric.ball (0 : ℂ) 1, (r : ℂ) * t ∈ Metric.ball (0 : ℂ) 1 :=
    fun t ht => w810138.w002377 hr hr1 ht
  have h0 : τ₁ 0 = τ 0 := by simp [hτ₁]
  have w415529 : w810138.w676963 τ₁ := w810138.w595993 w691869 hr hr1
  have w621076 : ∀ t ∈ Metric.ball (0 : ℂ) 1, w810138.w814753 M (τ₁ t) c₀ ≠ 0 := by
    intro t ht
    refine w713382 ?_
    rw [dist_zero_right]
    exact (w810138.w773819 hr ht).trans_le (min_le_left _ _)
  obtain ⟨𝔩, w504272, hws, w774804⟩ := w001722 τ₁ c₀ w415529 w621076
  rw [h0] at w504272 hws w774804
  have w386854 := w857782 g 𝔥 𝔩 N v τ₁ w₁ w415529.1 (w810138.w176135 hw hr hr1) (w810138.w069856 hw1 hr hr1)
    (by simpa [hw₁] using hw0) w424751 (by rwa [h0]) (by rwa [h0])
    (fun t ht => by rw [h0]; exact ⟨hws t ht, (hτ _ (hmem t ht)).2⟩)
  rw [h0] at w386854
  set Y : Set (w810138.w300491 g) := τ₁ '' Metric.ball 0 1 with hY
  set W : Set (w810138.w300491 g) :=
    {x ∈ w810138.w499241 g | ∀ f ∈ w810138.F.w357546 (w810138.w814753 M), (∀ y ∈ Y, f y = 0) → f x = 0} with hW
  have w245098 := w409611 g M 𝒯 w716499
  have hYX : Y ⊆ w810138.w499241 g := by
    rintro _ ⟨t, ht, rfl⟩
    exact w415529.2.1 t ht
  have hYW : Y ⊆ W := fun y hy => ⟨hYX hy, fun f _ hf => hf y hy⟩
  have w214974 : τ 0 ∈ Y := ⟨0, w747184, h0⟩
  have hpW : τ 0 ∈ W := hYW w214974
  have w598214 : w810138.F.w989219 (w810138.w499241 g) (w810138.F.w357546 (w810138.w814753 M)) W := by
    refine (hK2 _ _ _ _ _ w245098).1 Y hYX ⟨_, w214974⟩ ?_
    intro f hf f' hf' hff'
    have hd := w810138.w685484 hbase w415529.1 w415529.2.1 hf
    have hd' := w810138.w685484 hbase w415529.1 w415529.2.1 hf'
    rcases w810138.w458348 hd hd' (fun t ht => hff' _ ⟨t, ht, rfl⟩) with h | h
    · left
      rintro _ ⟨t, ht, rfl⟩
      exact h t ht
    · right
      rintro _ ⟨t, ht, rfl⟩
      exact h t ht
  have hWV : W ⊆ V := w810138.w867349 hV (by
    rintro _ ⟨t, ht, rfl⟩
    exact (hτ _ (hmem t ht)).1)
  obtain ⟨w298583, w041650⟩ := w205450 _ _ _ _ _ w245098
  have hprime := ((hK2 _ _ _ _ _ w245098).2 c₀).1 W w598214 ⟨_, hpW, hc₀⟩
  have w797508 := w041650 W c₀ w598214 ⟨_, hpW, hc₀⟩
  set a := w810138.F.dim (w810138.w499241 g) (w810138.F.w357546 (w810138.w814753 M)) W with ha
  have w775088 : w810138.w890648 a fun t => w810138.v455516 M c₀ (τ₁ t) := by
    intro j
    have hnot : ¬ w810138.F.w810372 (w810138.F.w255389 (w810138.w814753 M) c₀ W) j := by
      intro hind
      have := ((hK1 _ _ hprime.1).1 (a + 1)).2 ⟨j, hind⟩
      omega
    simp only [w810138.F.w810372, not_forall] at hnot
    obtain ⟨R, w465604, hR⟩ := hnot
    refine ⟨R, hR, fun t ht => ?_⟩
    have hx : w810138.F.v343061 (w810138.w814753 M) c₀ (τ₁ t) ∈
        w810138.F.v343061 (w810138.w814753 M) c₀ '' {x ∈ W | w810138.w814753 M x c₀ ≠ 0} :=
      ⟨τ₁ t, ⟨hYW ⟨t, ht, rfl⟩, w621076 t ht⟩, rfl⟩
    have := (MvPolynomial.mem_vanishingIdeal_iff.1 w465604) _ hx
    simpa [MvPolynomial.aeval_rename, w810138.F.v343061, w810138.v455516, Function.comp_def] using this
  have w951197 := w774804 _ a w386854 w775088
  obtain ⟨w650061, hadm₂, w831474, -, w522692⟩ := (w624923 g (τ 0)).2.2.1 𝔩 w504272
  have w099264 := ((w624923 g (τ 0)).2.1 𝔥 hadm).2.2.2.2.2 w424745.le
  rw [← w099264] at w522692
  have hle : w810138.w457948 w650061 (τ 0) ≤ w810138.sd (τ 0) + a := by omega
  obtain ⟨w291036, w180018, -⟩ := (w624923 g (τ 0)).2.1 w650061 hadm₂
  obtain ⟨hS₂, w931163⟩ := (w673981 g M 𝒯 w716499).1 w650061 (τ 0) w291036
  have w700420 : ∀ x : w810138.w300491 g, w810138.v089970 (1 : w810138.w467740 g).1 x = x := by
    intro x
    rw [(hL2 g).1]
    simpa [w810138.v886128] using ((hL2 g).2.2.1 x).1
  have w879875 : W ⊆ w810138.w059429 (w810138.w006465 g M) (w810138.v460018 w650061 (τ 0)) := w810138.w867349 hS₂.1 (by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨1, (w810138.w006465 g M).one_mem, τ₁ t, ?_, (w700420 _).symm⟩
    rw [← w180018]
    exact w831474 (hws t ht))
  have w164658 : w810138.w733592 (w810138.w006465 g M) (w810138.w059429 (w810138.w006465 g M) (w810138.v460018 w650061 (τ 0))) :=
    ((w155431 g M 𝒯 w716499).1 _).2 ⟨w650061, τ 0, hadm₂, rfl⟩
  have hmono := (hN1 _ _ _ w298583).2.2.2.1
  obtain ⟨w107316, w011928, -⟩ := (w624923 g (τ 0)).2.2.2 hps
  obtain ⟨hO, -⟩ := (w673981 g M 𝒯 w716499).1 ⊥ (τ 0) w107316
  rw [w011928] at hO
  have w290829 : w810138.w059429 (w810138.w006465 g M) {τ 0} ⊆ W := by
    rintro x ⟨γ, hγ, y, rfl, rfl⟩
    rw [← hA.2.2.2.2.2.1 W w598214.1]
    exact ⟨γ, hγ, τ 0, hpW, rfl⟩
  have w313416 : w810138.w059429 (w810138.w006465 g M) {τ 0} ≠ W := by
    intro w028045
    exact w810138.w975083 w415529
      (((w810138.w607484 _ _).mono (w028045 ▸ hYW)))
  have w748647 : 1 ≤ a := by
    have := ((hN1 _ _ _ w298583).2.2.2.2 _ hO).2 W w598214 (ssubset_of_subset_of_ne w290829 w313416)
    omega
  refine ⟨W, w598214, hpW, hWV, w748647, fun x hx => ?_⟩
  obtain ⟨w464930, -, -⟩ := (w155431 g M 𝒯 w716499).2.2 x hx.1
  obtain ⟨-, w851192, -⟩ := (w155431 g M 𝒯 w716499).2.2 (τ 0) hps
  have h1 := hmono _ _ (w464930.2 ⟨w164658, w879875 hx⟩)
  have h2 : w810138.F.dim (w810138.w499241 g) (w810138.F.w357546 (w810138.w814753 M)) (w810138.w245002 M (τ 0)) = w810138.sd (τ 0) := w851192
  have h3 : w810138.F.dim (w810138.w499241 g) (w810138.F.w357546 (w810138.w814753 M)) (w810138.w059429 (w810138.w006465 g M) (w810138.v460018 w650061 (τ 0))) =
      w810138.w457948 w650061 (τ 0) := w931163
  omega
