import P.M40020

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace w439130.w705092.Order
open w772194 (v506607 w142498)

private lemma w611734 {X : Type} (C : w166840 X 1) : IsClosed (v852754 C) := by
  have h : Continuous fun t : ℂ => MvPolynomial.eval (v749107 t) C.Δ :=
    (MvPolynomial.continuous_eval C.Δ).comp (continuous_pi fun _ => continuous_id)
  exact isClosed_eq h continuous_const

private lemma w513063 {w : ℂ → ℝ} {s : Set ℂ} (hs : IsOpen s) (hw : ContDiffOn ℝ 2 w s) :
    ContinuousOn (w183201 w) s := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ w) s := hw.fderiv_of_isOpen hs (by norm_num)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ w)) s := h1.continuousOn_fderiv_of_isOpen hs le_rfl
  unfold w183201
  exact ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const).add
    ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const)

private lemma w729583 {X ι : Type} [TopologicalSpace X] {C : w166840 X 1} {β : ι → Option ℂ}
    {e : ι → ℕ} {σ : ι → ℂ → X} {r₀ r : ℝ} {b : Option ℂ} (hC : C.w038698 β e σ r₀)
    (hb : ∀ c, b = some c → c ∈ v852754 C) (hr : 0 < r) (hr' : r < r₀) (θ : ℝ) : v549216 b r θ ∉ v852754 C := by
  intro h
  obtain ⟨hr₀, hsep, -, -⟩ := hC
  obtain ⟨h1, h2⟩ := hsep (v549216 b r θ) h
  cases b with
  | none =>
    have hn : ‖v549216 none r θ‖ = r⁻¹ := by
      simp [v549216, norm_circleMap_zero, abs_of_pos hr]
    have : r₀⁻¹ < r⁻¹ := inv_strictAnti₀ hr hr'
    rw [hn] at h1
    linarith
  | some c =>
    have hc : MvPolynomial.eval (fun _ => c) C.Δ = 0 := hb c rfl
    have hn : ‖c - v549216 (some c) r θ‖ = r := by
      show ‖c - circleMap c r θ‖ = r
      rw [norm_sub_rev, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr]
    have w713276 : c ≠ v549216 (some c) r θ := by
      intro w005232
      have h0 : ‖c - v549216 (some c) r θ‖ = 0 := by rw [sub_eq_zero.2 w005232, norm_zero]
      linarith
    have := h2 c hc w713276
    rw [hn] at this
    linarith

private lemma w469695 {e : ℕ} {r r₀ : ℝ} (he : 0 < e) (hr : 0 < r) (hr' : r < r₀) (θ : ℝ) :
    circleMap 0 (r ^ ((e : ℝ)⁻¹)) θ ∈ w940834 e r₀ := by
  have hρ : 0 < r ^ ((e : ℝ)⁻¹) := Real.rpow_pos_of_pos hr _
  have hn : ‖circleMap 0 (r ^ ((e : ℝ)⁻¹)) θ‖ = r ^ ((e : ℝ)⁻¹) := by
    rw [norm_circleMap_zero, abs_of_pos hρ]
  refine ⟨?_, ?_⟩
  · intro h0
    rw [h0, norm_zero] at hn
    exact hρ.ne' hn.symm
  · rw [hn, Real.rpow_inv_natCast_pow hr.le he.ne']
    exact hr'

private lemma w271585 (β : Option ℂ) (e : ℕ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ContDiff ℝ 1 fun θ => w946858 β e (circleMap 0 ρ θ) := by
  cases β with
  | none =>
    simp only [w946858, Option.elim]
    refine ((contDiff_circleMap 0 ρ).pow e).inv fun θ => pow_ne_zero _ ?_
    intro h0
    have hn := norm_circleMap_zero ρ θ
    rw [h0, norm_zero] at hn
    exact hρ (abs_eq_zero.1 hn.symm)
  | some c =>
    simp only [w946858, Option.elim]
    exact contDiff_const.add ((contDiff_circleMap 0 ρ).pow e)

private lemma w668152 (b : Option ℂ) {r : ℝ} (hr : r ≠ 0) : ContDiff ℝ 1 (v549216 b r) := by
  cases b with
  | none =>
    have : v549216 none r = fun θ => (circleMap 0 r θ)⁻¹ := rfl
    rw [this]
    refine (contDiff_circleMap 0 r).inv fun θ h0 => ?_
    have hn := norm_circleMap_zero r θ
    rw [h0, norm_zero] at hn
    exact hr (abs_eq_zero.1 hn.symm)
  | some c => exact contDiff_circleMap c r

private lemma w023979 {e : ℕ} (he : 0 < e) :
    Tendsto (fun r : ℝ => r ^ ((e : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) := by
  have w681963 : (0 : ℝ) < (e : ℝ)⁻¹ := by positivity
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := (Real.continuousAt_rpow_const 0 (e : ℝ)⁻¹ (Or.inr w681963.le)).tendsto
    rw [Real.zero_rpow w681963.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr using Real.rpow_pos_of_pos hr _

private lemma w367847 {X : Type} {F : Set X} (hF : F.Finite) {μ : X → ℝ}
    (hμ : ∀ x ∈ F, 0 ≤ μ x) {c : ℝ} (hc : 0 ≤ c) :
    ∑ᶠ x ∈ F, √(μ x) * c ≤ F.ncard * (√(∑ᶠ x ∈ F, μ x) * c) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hF, finsum_mem_eq_finite_toFinset_sum _ hF,
    Set.ncard_eq_toFinset_card F hF]
  have key : ∀ x ∈ hF.toFinset, √(μ x) * c ≤ √(∑ y ∈ hF.toFinset, μ y) * c := by
    intro x hx
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hc
    exact Finset.single_le_sum (fun y hy => hμ y ((Set.Finite.mem_toFinset hF).1 hy)) hx
  calc ∑ x ∈ hF.toFinset, √(μ x) * c ≤ ∑ _x ∈ hF.toFinset, √(∑ y ∈ hF.toFinset, μ y) * c :=
        Finset.sum_le_sum key
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma w111629 {X : Type} {F : Set X} (hF : F.Finite) (a : X → ℂ →L[ℝ] ℝ) (v : ℂ) :
    (∑ᶠ x ∈ F, a x) v = ∑ᶠ x ∈ F, a x v := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hF, finsum_mem_eq_finite_toFinset_sum _ hF,
    FunLike.coe_sum, Finset.sum_apply]

private lemma w723573 {f g : ℝ → ℝ} {l : ℝ} (hl : 0 ≤ l) (hg : IntervalIntegrable g volume 0 l)
    (hle : ∀ θ ∈ Icc 0 l, f θ ≤ g θ) (hg0 : ∀ θ ∈ Icc 0 l, 0 ≤ g θ) :
    ∫ θ in (0 : ℝ)..l, f θ ≤ ∫ θ in (0 : ℝ)..l, g θ := by
  by_cases hf : IntervalIntegrable f volume 0 l
  · exact intervalIntegral.integral_mono_on hl hf hg hle
  · rw [intervalIntegral.integral_undef hf]
    exact intervalIntegral.integral_nonneg hl hg0

theorem w542468 : w797542 := by
  intro w727006 w868211 w188099 w726642 X Z G T _ _ _ _ _ C π c w μ a u k β e σ r₀ m b hC hπ hconn
    w234761 w836948 hb
  obtain ⟨ha, hμ, hμ0, hW, -, w915532⟩ := w868211 X Z G T C π c w μ a u hC hπ hconn
  have w291618 := (w727006.w793227 1 X C hC).2.1
  have w000881 := Filter.eventually_all.2 fun i =>
    (w023979 (w234761.2.2.1 i).1).eventually (w836948 i)
  filter_upwards [w000881, Ioo_mem_nhdsGT w234761.1] with r w369405 hr
  have hI : ∀ i ∈ Finset.univ.filter (fun i => β i = b),
      |(∫ θ in (0 : ℝ)..2 * Real.pi, a (σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))
          (deriv (fun θ => w946858 b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) θ)) - m i| ≤
        ∫ θ in (0 : ℝ)..2 * Real.pi, √(μ (σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))) *
          ‖deriv (fun θ => w946858 b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) θ‖ := by
    intro i hi
    have hβ : β i = b := (Finset.mem_filter.1 hi).2
    obtain ⟨he, -, hcont, hσ⟩ := w234761.2.2.1 i
    have hρ : 0 < r ^ ((e i : ℝ)⁻¹) := Real.rpow_pos_of_pos hr.1 _
    have hmem := w469695 he hr.1 hr.2
    refine w188099 X Z G T C π c w μ a u (fun θ => σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))
      (fun θ => w946858 b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) (2 * Real.pi) (m i) hC hπ hconn
      Real.two_pi_pos ?_ (w271585 b (e i) hρ.ne') ?_ ?_ (w369405 i)
    · exact (hcont.comp_continuous (continuous_circleMap 0 _) hmem).continuousOn
    · intro θ _
      obtain ⟨h1, h2⟩ := hσ _ (hmem θ)
      exact ⟨h1, hβ ▸ h2⟩
    · have h := periodic_circleMap 0 (r ^ ((e i : ℝ)⁻¹)) 0
      rw [zero_add] at h
      simp only [h]
  have w203289 : w149455 (fun t v => ∑ᶠ x ∈ C.v288850 (v749107 t), a x v) b r = ∑ i with β i = b,
      ∫ θ in (0 : ℝ)..2 * Real.pi, a (σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))
        (deriv (fun θ => w946858 b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) θ) := by
    refine w726642 X C k β e σ r₀ r (fun x => ⇑(a x)) b w234761 hr.1 hr.2 hb ?_ ?_
    · exact (ha.comp continuousOn_fst fun p hp => hp.1).clm_apply continuousOn_snd
    · intro x v l _
      exact (a x).map_smul l v
  have w392273 : w149455 (fun t v => ∑ᶠ x ∈ C.v288850 (v749107 t), √(μ x) * ‖v‖) b r = ∑ i with β i = b,
      ∫ θ in (0 : ℝ)..2 * Real.pi, √(μ (σ i (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ))) *
        ‖deriv (fun θ => w946858 b (e i) (circleMap 0 (r ^ ((e i : ℝ)⁻¹)) θ)) θ‖ := by
    refine w726642 X C k β e σ r₀ r (fun x v => √(μ x) * ‖v‖) b w234761 hr.1 hr.2 hb ?_ ?_
    · exact (Real.continuous_sqrt.comp_continuousOn (hμ.comp continuousOn_fst fun p hp => hp.1)).mul
        (continuous_norm.comp continuous_snd).continuousOn
    · intro x v l hl
      simp only [norm_smul, Real.norm_of_nonneg hl]
      ring
  have hA : w149455 (fun t => ⇑(∑ᶠ x ∈ C.v288850 (v749107 t), a x)) b r =
      w149455 (fun t v => ∑ᶠ x ∈ C.v288850 (v749107 t), a x v) b r := by
    unfold w149455
    congr 1
    funext θ
    exact w111629 (hC.2.2.2 _) a _
  have hB : w149455 (fun t v => ∑ᶠ x ∈ C.v288850 (v749107 t), √(μ x) * ‖v‖) b r ≤
      C.v957260 * w149455 (fun t v => √(w183201 (fun t => ∑ᶠ x ∈ C.v288850 (v749107 t), w x) t) * ‖v‖) b r := by
    have w292249 := w513063 (w611734 C).isOpen_compl hW
    have w139471 := w668152 b hr.1.ne'
    have hnot := w729583 w234761 hb hr.1 hr.2
    unfold w149455
    rw [← intervalIntegral.integral_const_mul]
    refine w723573 Real.two_pi_pos.le ?_ ?_ ?_
    · refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_const.mul ((Real.continuous_sqrt.comp (w292249.comp_continuous w139471.continuous hnot)).mul
        (w139471.continuous_deriv le_rfl).norm)
    · intro θ _
      have ht := hnot θ
      dsimp only
      rw [(w915532 _ ht).1, ← w291618 (v749107 (v549216 b r θ)) ht]
      exact w367847 (hC.2.2.2 _) (fun x hx => hμ0 x hx.1) (norm_nonneg _)
    · intro θ _
      positivity
  rw [hA, w203289, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hI).trans ?_)
  rw [← w392273]
  exact hB

end w439130.w705092.Order
