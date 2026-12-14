import P.M61363
import P.M72681
import P.M00215
import P.M17886

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate InnerProductSpace

namespace w439130.w772194

variable {n : ℕ}


private lemma w168980 (y v : v506607 n) : w117638 (fun _ : v506607 n => (0 : ℂ)) y v = 0 := by
  simp [w117638]

private lemma w976436 {θ θ' : v506607 n → ℂ} {y : v506607 n} (h : DifferentiableAt ℝ θ y)
    (h' : DifferentiableAt ℝ θ' y) (v : v506607 n) :
    w117638 (fun z => θ z + θ' z) y v = w117638 θ y v + w117638 θ' y v := by
  have := fderiv_add h h'
  simp only [w117638, show (fun z => θ z + θ' z) = θ + θ' from rfl, this, ContinuousLinearMap.add_apply]
  ring

private lemma w953821 (c : ℂ) {θ : v506607 n → ℂ} {y : v506607 n} (h : DifferentiableAt ℝ θ y)
    (v : v506607 n) : w117638 (fun z => c * θ z) y v = c * w117638 θ y v := by
  simp only [w117638, show (fun z => c * θ z) = c • θ from rfl, fderiv_const_smul h c, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma w988967 {θ : v506607 n → ℂ} (hθ : ContDiff ℝ ∞ θ) (v : v506607 n) :
    Continuous fun y => w117638 θ y v := by
  have h := hθ.continuous_fderiv (by simp)
  exact ((h.clm_apply continuous_const).add (continuous_const.mul (h.clm_apply continuous_const))).div_const 2

private lemma w124862 {θ : v506607 n → ℂ} {y : v506607 n} (hy : y ∉ tsupport θ) (v : v506607 n) :
    w117638 θ y v = 0 := by
  have : fderiv ℝ θ y = 0 := by
    have h := mt (fun h => tsupport_fderiv_subset (𝕜 := ℝ) h) hy
    exact image_eq_zero_of_notMem_tsupport h
  simp [w117638, this]

private lemma w301531 {Ω : Set (v506607 n)} (w976298 : IsOpen Ω) {u w : v506607 n → ℂ}
    (hu : ContinuousOn u Ω) (hw : Continuous w) (hwc : HasCompactSupport w) (hws : tsupport w ⊆ Ω) :
    MemLp (fun y => u y * w y) 2 (volume.restrict Ω) := by
  have hc : Continuous fun y => u y * w y := by
    refine continuous_of_tsupport fun y hy => ?_
    have w635256 : y ∈ Ω := hws (tsupport_mul_subset_right hy)
    exact ((hu y w635256).continuousAt (w976298.mem_nhds w635256)).mul hw.continuousAt
  exact (hc.memLp_of_hasCompactSupport hwc.mul_left).restrict _

private def w014716 (φ ψ : v506607 n → ℝ) (y : v506607 n) : ℝ := Real.exp ((φ y - 2 * ψ y) / 2)

private lemma w314063 (φ ψ : v506607 n → ℝ) (y : v506607 n) : 0 < w014716 φ ψ y := Real.exp_pos _

private lemma w472562 {Ω : Set (v506607 n)} {φ ψ : v506607 n → ℝ} (hφ : ContinuousOn φ Ω)
    (hψ : ContinuousOn ψ Ω) : ContinuousOn (w014716 φ ψ) Ω :=
  ((hφ.sub (continuousOn_const.mul hψ)).div_const 2).rexp

private def w025626 (φ ψ : v506607 n → ℝ) (θ : Fin n → v506607 n → ℂ) (y : v506607 n) : ℂ :=
  (w014716 φ ψ y : ℂ) * conj (∑ j, w117638 (θ j) y (w984732 j))

private lemma w197192 {θ : Fin n → v506607 n → ℂ} {y : v506607 n} (hy : y ∉ ⋃ j, tsupport (θ j)) :
    ∑ j, w117638 (θ j) y (w984732 j) = 0 :=
  Finset.sum_eq_zero fun j _ => w124862 (fun h => hy (mem_iUnion.2 ⟨j, h⟩)) _

private lemma w582209 {Ω : Set (v506607 n)} (w976298 : IsOpen Ω) {φ ψ : v506607 n → ℝ}
    (hφ : ContinuousOn φ Ω) (hψ : ContinuousOn ψ Ω) {θ : Fin n → v506607 n → ℂ} (hθ : ∀ j, w553128 Ω (θ j)) :
    MemLp (w025626 φ ψ θ) 2 (volume.restrict Ω) := by
  have hK : IsCompact (⋃ j, tsupport (θ j)) := isCompact_iUnion fun j => (hθ j).2.1
  have hKc : IsClosed (⋃ j, tsupport (θ j)) := isClosed_iUnion_of_finite fun j => isClosed_tsupport _
  have w099806 : (⋃ j, tsupport (θ j)) ⊆ Ω := iUnion_subset fun j => (hθ j).2.2
  have hw : Continuous fun y => conj (∑ j, w117638 (θ j) y (w984732 j)) :=
    continuous_conj.comp (continuous_finsetSum _ fun j _ => w988967 (hθ j).1 _)
  have hsupp : tsupport (fun y => conj (∑ j, w117638 (θ j) y (w984732 j))) ⊆ ⋃ j, tsupport (θ j) :=
    closure_minimal (fun y hy => by
      by_contra h
      exact hy (by simp [w197192 h])) hKc
  exact w301531 w976298 (continuous_ofReal.comp_continuousOn
    (w472562 hφ hψ)) hw (hK.of_isClosed_subset (isClosed_tsupport _) hsupp)
    (hsupp.trans w099806)

private lemma w870869 {Ω : Set (v506607 n)} : w553128 Ω (0 : v506607 n → ℂ) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

private lemma w252431 {Ω : Set (v506607 n)} {θ θ' : v506607 n → ℂ} (h : w553128 Ω θ) (h' : w553128 Ω θ') :
    w553128 Ω fun z => θ z + θ' z :=
  ⟨h.1.add h'.1, h.2.1.add h'.2.1, (tsupport_add θ θ').trans (union_subset h.2.2 h'.2.2)⟩

private lemma w113074 {Ω : Set (v506607 n)} (c : ℂ) {θ : v506607 n → ℂ} (h : w553128 Ω θ) :
    w553128 Ω fun z => c * θ z :=
  ⟨contDiff_const.mul h.1, h.2.1.mul_left, (tsupport_mul_subset_right).trans h.2.2⟩

private lemma w415891 (φ ψ : v506607 n → ℝ) {θ θ' : Fin n → v506607 n → ℂ}
    (h : ∀ j, ContDiff ℝ ∞ (θ j)) (h' : ∀ j, ContDiff ℝ ∞ (θ' j)) (y : v506607 n) :
    w025626 φ ψ (fun j z => θ j z + θ' j z) y = w025626 φ ψ θ y + w025626 φ ψ θ' y := by
  simp only [w025626, w976436 ((h _).differentiable (by simp) y) ((h' _).differentiable (by simp) y),
    Finset.sum_add_distrib, map_add, mul_add]

private lemma w691923 (φ ψ : v506607 n → ℝ) (c : ℂ) {θ : Fin n → v506607 n → ℂ}
    (h : ∀ j, ContDiff ℝ ∞ (θ j)) (y : v506607 n) :
    w025626 φ ψ (fun j z => conj c * θ j z) y = c * w025626 φ ψ θ y := by
  simp only [w025626, w953821 _ ((h _).differentiable (by simp) y), ← Finset.mul_sum, map_mul,
    conj_conj]
  ring

private lemma w799615 {Ω : Set (v506607 n)} (w976298 : IsOpen Ω) {u w : v506607 n → ℂ}
    (hu : ContinuousOn u Ω) (hw : Continuous w) (hws : tsupport w ⊆ Ω) : Continuous fun y => u y * w y := by
  refine continuous_of_tsupport fun y hy => ?_
  have w635256 : y ∈ Ω := hws (tsupport_mul_subset_right hy)
  exact ((hu y w635256).continuousAt (w976298.mem_nhds w635256)).mul hw.continuousAt

private lemma w995300 {Ω : Set (v506607 n)} (X : Lp ℂ 2 (volume.restrict Ω)) :
    ∫ a in Ω, ‖X a‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [← @inner_self_eq_norm_sq ℂ, MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner X X)]
  exact integral_congr_ae (ae_of_all _ fun a => (inner_self_eq_norm_sq (𝕜 := ℂ) (X a)).symm)

private lemma w582728 {θ : v506607 n → ℂ} (v : v506607 n) :
    tsupport (fun y => w117638 θ y v) ⊆ tsupport θ :=
  closure_minimal (fun y hy => by
    by_contra h
    exact hy (w124862 h v)) (isClosed_tsupport _)

private lemma w055938 {Ω : Set (v506607 n)} (w976298 : IsOpen Ω) {u θ : v506607 n → ℂ}
    (hu : ContinuousOn u Ω) (hθ : w553128 Ω θ) (v : v506607 n) : Integrable fun y => u y * w117638 θ y v :=
  (w799615 w976298 hu (w988967 hθ.1 v) ((w582728 v).trans hθ.2.2)
    ).integrable_of_hasCompactSupport
    (show HasCompactSupport (fun y => w117638 θ y v) from
      hθ.2.1.of_isClosed_subset (isClosed_tsupport _) (w582728 v)).mul_left

theorem w046988 : w353287 := by
  intro _ hW w304361 n Ω g F φ₀ φ ψ w976298 hD hφ hψ w052155 hη hg hf
  obtain ⟨η, b, w430726, w402930, w237852⟩ := hη
  by_cases hM : v296260 Ω F (φ - 2 • ψ) = ⊤
  · exact ⟨fun _ => 0, differentiableOn_const _, by rw [hM]; simp⟩
  have hM' : v296260 Ω F (φ - 2 • ψ) < ⊤ := lt_top_iff_ne_top.2 hM
  have w605668 : MeasurableSet Ω := w976298.measurableSet
  have hφc : ContinuousOn φ Ω := hφ.continuousOn
  have w363611 : ContinuousOn ψ Ω := hψ.continuousOn
  have w783857 : ContinuousOn g Ω := hD.1.continuousOn
  have hwc : ContinuousOn (w014716 φ ψ) Ω := w472562 hφc w363611
  have w696798 : ∀ y, ((w014716 φ ψ y)⁻¹) ^ 2 = Real.exp (-(φ - 2 • ψ) y) := fun y => by
    simp only [w014716, Pi.sub_apply, Pi.smul_apply, ← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have w831171 : ContinuousOn (fun y => (w014716 φ ψ y : ℂ)⁻¹) Ω :=
    (continuous_ofReal.comp_continuousOn hwc).inv₀ fun y _ => Complex.ofReal_ne_zero.2 (w314063 φ ψ y).ne'
  have w492248 : ∀ y, ‖(w014716 φ ψ y : ℂ)⁻¹‖ = (w014716 φ ψ y)⁻¹ := fun y => by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (w314063 φ ψ y)]
  have w723505 : MemLp (fun y => g y * (w014716 φ ψ y : ℂ)⁻¹) 2 (volume.restrict Ω) := by
    have hcont : ContinuousOn (fun y => g y * (w014716 φ ψ y : ℂ)⁻¹) Ω := w783857.mul w831171
    have hmeas : AEStronglyMeasurable (fun y => g y * (w014716 φ ψ y : ℂ)⁻¹) (volume.restrict Ω) :=
      hcont.aestronglyMeasurable w605668
    refine (memLp_two_iff_integrable_sq_norm hmeas).2 ⟨hmeas.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => by positivity)]
    have : ∫⁻ y in Ω, ENNReal.ofReal (‖g y * (w014716 φ ψ y : ℂ)⁻¹‖ ^ 2) =
        v296260 Ω (fun y => ‖g y‖ ^ 2) (φ - 2 • ψ) := by
      unfold v296260
      refine lintegral_congr fun y => ?_
      rw [norm_mul, mul_pow, w492248, w696798]
    rw [this]; exact hg
  set μ := volume.restrict Ω with hμ
  set G : Lp ℂ 2 μ := w723505.toLp _ with hG
  have w672845 : ∀ θ : Fin n → v506607 n → ℂ, (∀ j, w553128 Ω (θ j)) → MemLp (w025626 φ ψ θ) 2 μ :=
    fun θ hθ => w582209 w976298 hφc w363611 hθ
  let V : Submodule ℂ (Lp ℂ 2 μ) :=
    { carrier := {x | ∃ θ : Fin n → v506607 n → ℂ, ∃ hθ : ∀ j, w553128 Ω (θ j), x = (w672845 θ hθ).toLp _}
      add_mem' := by
        rintro x x' ⟨θ, hθ, rfl⟩ ⟨θ', w425588, rfl⟩
        refine ⟨fun j z => θ j z + θ' j z, fun j => w252431 (hθ j) (w425588 j), ?_⟩
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun y =>
          (w415891 φ ψ (fun j => (hθ j).1) (fun j => (w425588 j).1) y).symm)
      zero_mem' := by
        refine ⟨fun _ => 0, fun _ => w870869, ?_⟩
        rw [← MemLp.toLp_zero]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun y => by
          simp [w025626, show (0 : v506607 n → ℂ) = fun _ => 0 from rfl, w168980])
        exact MemLp.zero
      smul_mem' := by
        rintro c x ⟨θ, hθ, rfl⟩
        refine ⟨fun j z => conj c * θ j z, fun j => w113074 _ (hθ j), ?_⟩
        rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun y => (w691923 φ ψ c (fun j => (hθ j).1) y).symm) }
  have hgd : ContDiffOn ℝ 1 g Ω := hD.1.of_le (by simp)
  have w036682 : ∀ x ∈ V, ‖⟪x, G⟫_ℂ‖ ^ 2 ≤ 2 * (v296260 Ω F (φ - 2 • ψ)).toReal * ‖x‖ ^ 2 := by
    rintro x ⟨θ, hθ, rfl⟩
    have hinner : ⟪(w672845 θ hθ).toLp _, G⟫_ℂ = -∑ j, ∫ y, w117638 g y (w984732 j) * θ j y := by
      rw [MeasureTheory.L2.inner_def]
      calc ∫ y, ⟪((w672845 θ hθ).toLp _ : Lp ℂ 2 μ) y, G y⟫_ℂ ∂μ
          = ∫ y in Ω, ∑ j, g y * w117638 (θ j) y (w984732 j) := by
            refine integral_congr_ae ?_
            filter_upwards [MemLp.coeFn_toLp (w672845 θ hθ), MemLp.coeFn_toLp w723505] with y h1 h2
            rw [h1, h2, RCLike.inner_apply', w025626, map_mul, conj_conj, Complex.conj_ofReal]
            have hc : (w014716 φ ψ y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (w314063 φ ψ y).ne'
            rw [show ∀ a b c : ℂ, c * a * (b * c⁻¹) = b * a * c * c⁻¹ from fun a b c => by ring,
              mul_inv_cancel_right₀ hc, Finset.mul_sum]
        _ = ∑ j, ∫ y in Ω, g y * w117638 (θ j) y (w984732 j) :=
            integral_finsetSum _ fun j _ => (w055938 w976298 w783857 (hθ j) _).restrict
        _ = ∑ j, ∫ y, g y * w117638 (θ j) y (w984732 j) := Finset.sum_congr rfl fun j _ =>
            setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
              rw [w124862 (fun h => hy ((hθ j).2.2 h)), mul_zero]
        _ = -∑ j, ∫ y, w117638 g y (w984732 j) * θ j y := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun j _ =>
              v943182.w728462 w976298 hgd (hθ j) _
    have hnorm : ‖((w672845 θ hθ).toLp _ : Lp ℂ 2 μ)‖ ^ 2 =
        ∫ y in Ω, ‖∑ j, w117638 (θ j) y (w984732 j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y) := by
      rw [← w995300]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (w672845 θ hθ)] with y h1
      rw [h1, w025626, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (w314063 φ ψ y),
        Complex.norm_conj, mul_pow, w014716, ← Real.exp_nat_mul, mul_comm]
      congr 2; push_cast; ring
    rw [hinner, norm_neg, hnorm]
    exact w316222.w669609 hW w976298 hD hφ hψ w052155 η b w430726 w402930 w237852 hf hM' θ hθ
  set hL := Vᗮ.starProjection G with w017120
  have w332425 : hL ∈ Vᗮ := Vᗮ.starProjection_apply_mem G
  have hbound : ‖G - hL‖ ^ 2 ≤ 2 * (v296260 Ω F (φ - 2 • ψ)).toReal :=
    w688581.w242539 V G _ (by positivity) w036682
  have w492371 : ∀ θ, w553128 Ω θ → ∀ j, ∫ y in Ω, (w014716 φ ψ y : ℂ) * hL y * w117638 θ y (w984732 j) = 0 := by
    intro θ hθ j
    have hθs : ∀ i, w553128 Ω (if i = j then θ else 0) := fun i => by
      split_ifs
      · exact hθ
      · exact w870869
    have hsum : ∀ y, ∑ i, w117638 (if i = j then θ else 0) y (w984732 i) = w117638 θ y (w984732 j) := fun y => by
      rw [Finset.sum_eq_single j (fun i _ hij => by
        rw [ite_eq_right_iff.2 (fun h => absurd h hij), show (0 : v506607 n → ℂ) = fun _ => 0 from rfl, w168980]) (by simp)]
      simp
    have h0 := (Submodule.mem_orthogonal V hL).1 w332425 _ ⟨_, hθs, rfl⟩
    rw [MeasureTheory.L2.inner_def] at h0
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (w672845 _ hθs)] with y h1
    rw [h1, RCLike.inner_apply', w025626, hsum, map_mul, conj_conj, Complex.conj_ofReal]
    ring
  have hloc : LocallyIntegrableOn (fun y => (w014716 φ ψ y : ℂ) * hL y) Ω :=
    (locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp hL).locallyIntegrable
      (by norm_num))).continuousOn_mul (continuous_ofReal.comp_continuousOn hwc) w976298.isLocallyClosed
  obtain ⟨h, hdiff, hae⟩ := w304361 n Ω _ w976298 hloc w492371
  refine ⟨h, hdiff, ?_⟩
  have hfin : v296260 Ω (fun y => ‖g y - h y‖ ^ 2) (φ - 2 • ψ) = ENNReal.ofReal (‖G - hL‖ ^ 2) := by
    rw [← w995300, ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _))
      (ae_of_all _ fun _ => by positivity)]
    unfold v296260
    refine lintegral_congr_ae ?_
    filter_upwards [hae, Lp.coeFn_sub G hL, MemLp.coeFn_toLp w723505] with y h1 h2 h3
    have hc : (w014716 φ ψ y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (w314063 φ ψ y).ne'
    have w946270 : hL y = h y * (w014716 φ ψ y : ℂ)⁻¹ := by
      rw [← h1]; field_simp
    have w977972 : G y = g y * (w014716 φ ψ y : ℂ)⁻¹ := h3
    rw [h2]
    simp only [Pi.sub_apply]
    rw [w977972, w946270, ← sub_mul, norm_mul, mul_pow, w492248, w696798]
    rfl
  rw [hfin]
  calc ENNReal.ofReal (‖G - hL‖ ^ 2) ≤ ENNReal.ofReal (2 * (v296260 Ω F (φ - 2 • ψ)).toReal) :=
        ENNReal.ofReal_le_ofReal hbound
    _ = 2 * v296260 Ω F (φ - 2 • ψ) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hM]; simp

end w439130.w772194
