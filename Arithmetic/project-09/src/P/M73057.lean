import P.M61363
import P.M14293

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff
open w439130.w772194.w283975.w122556

namespace w439130.w772194

variable {n : ℕ}

private lemma w668776.w350073 {Ω K : Set (v506607 n)} {w : v506607 n → ℝ} (hw : w668776 Ω w)
    (hK : IsCompact K) (w099806 : K ⊆ Ω) : ∃ b, ∀ z ∈ K, |w z| ≤ b := by
  obtain ⟨B, hB⟩ := (hw.1.mono w099806).bddAbove_of_isCompact hK
  choose! β hβ using hw.2
  obtain ⟨t, w858620, hcover⟩ := hK.elim_nhds_subcover (fun y => {z | β y ≤ w z})
    (fun y hy => hβ y (w099806 hy))
  refine ⟨max B (∑ y ∈ t, |β y|), fun z hz => abs_le.2 ⟨?_, ?_⟩⟩
  · obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hcover hz)
    have h1 : |β y| ≤ ∑ y ∈ t, |β y| := Finset.single_le_sum (fun y _ => abs_nonneg (β y)) hy
    have h2 : -|β y| ≤ β y := neg_abs_le _
    have h3 : β y ≤ w z := hzy
    linarith [le_max_right B (∑ y ∈ t, |β y|)]
  · exact (hB ⟨z, hz, rfl⟩).trans (le_max_left _ _)

private lemma w668776.w388808 {Ω K : Set (v506607 n)} {w : v506607 n → ℝ} (hw : w668776 Ω w)
    (hK : IsClosed K) (w099806 : K ⊆ Ω) : Measurable (K.indicator w) := by
  refine measurable_of_Iio fun a => ?_
  obtain ⟨u, hu, hua⟩ := upperSemicontinuousOn_iff_preimage_Iio.1 (hw.1.mono w099806) a
  have : K.indicator w ⁻¹' Iio a = (K ∩ u) ∪ (Kᶜ ∩ {_x | 0 < a}) := by
    ext x
    by_cases hx : x ∈ K
    · have := congrArg (x ∈ ·) hua
      simp only [mem_inter_iff, mem_preimage, mem_Iio, hx, true_and, eq_iff_iff] at this
      simp [hx, this]
    · simp [hx]
  rw [this]
  exact (hK.measurableSet.inter hu.measurableSet).union
    (hK.measurableSet.compl.inter (MeasurableSet.const _))

private lemma w004354 {ρ W : v506607 n → ℝ} {s b : ℝ} (hρ : w163219 ρ) (hs : 0 < s)
    (hW : Measurable W) (hb : ∀ z, |W z| ≤ b) : ContDiff ℝ 3 (w314126 ρ s W) := by
  set g : v506607 n → ℝ := fun t => (s ^ Module.finrank ℝ (v506607 n))⁻¹ * ρ ((-s⁻¹) • t) with hg
  have w770969 : HasCompactSupport ρ :=
    (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport ρ)
      (hρ.2.2.1.trans ball_subset_closedBall)
  have w783857 : HasCompactSupport g :=
    (w770969.comp_smul (neg_ne_zero.2 (inv_ne_zero hs.ne'))).mul_left
  have hgd : ContDiff ℝ 3 g :=
    contDiff_const.mul ((hρ.1.of_le (by simp)).comp (contDiff_const_smul _))
  have hWl : LocallyIntegrable W volume :=
    (locallyIntegrable_const b).mono hW.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using (hb x).trans (le_abs_self b))
  have hconv : w314126 ρ s W = convolution g W (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    funext x
    rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hg, mul_assoc]
    rw [integral_const_mul]
    have h1 := Measure.integral_comp_smul (μ := (volume : Measure (v506607 n)))
      (fun t => ρ ((-s⁻¹) • t) * W (x - t)) s
    have h2 : ∀ u : v506607 n, (-s⁻¹) • s • u = -u := fun u => by
      rw [smul_smul, neg_mul, inv_mul_cancel₀ hs.ne', neg_one_smul]
    simp only [h2] at h1
    have h3 := integral_neg_eq_self (fun u : v506607 n => ρ u * W (x + s • u)) (volume : Measure (v506607 n))
    simp only [smul_neg, ← sub_eq_add_neg] at h3
    rw [w314126, ← h3, h1, smul_eq_mul, abs_of_pos (by positivity)]
  rw [hconv]
  exact_mod_cast w783857.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (n := 3) hgd hWl


private lemma w473584 {d : ℕ} {ρ W : v506607 n → ℝ} {s b c₀ : ℝ} (hρ : w163219 ρ)
    (hW : Measurable W) (hb : ∀ z, |W z| ≤ b) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] v506607 n) (y : v506607 n)
    (h : ∀ ζ ∈ tsupport ρ, W (y + s • ζ) ≤
      ⨍ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, (W (y + s • ζ + L x) - c₀ * ‖x‖ ^ 2)) :
    w314126 ρ s W y ≤ ⨍ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, (w314126 ρ s W (y + L x) - c₀ * ‖x‖ ^ 2) := by
  set B := ball (0 : EuclideanSpace ℝ (Fin d)) 1
  set ν := volume.restrict B
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have w550054 : Integrable ρ := hρ.1.continuous.integrable_of_hasCompactSupport
    ((isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport ρ)
      (hρ.2.2.1.trans ball_subset_closedBall))
  have hq : Integrable (fun x : EuclideanSpace ℝ (Fin d) => c₀ * ‖x‖ ^ 2) ν :=
    ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) => c₀ * ‖x‖ ^ 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have w703229 : ∀ z, ‖W z‖ ≤ b := fun z => by simpa [Real.norm_eq_abs] using hb z
  have hH : Integrable (fun p : v506607 n × EuclideanSpace ℝ (Fin d) => W (y + s • p.1 + L p.2) * (ρ p.1 * 1))
      (volume.prod ν) :=
    (w550054.mul_prod (integrable_const (1 : ℝ))).bdd_mul
      (hW.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun p => w703229 _)
  have hK : Integrable (fun p : v506607 n × EuclideanSpace ℝ (Fin d) => ρ p.1 * (c₀ * ‖p.2‖ ^ 2))
      (volume.prod ν) := w550054.mul_prod hq
  set F : v506607 n → EuclideanSpace ℝ (Fin d) → ℝ := fun ζ x => ρ ζ * (W (y + s • ζ + L x) - c₀ * ‖x‖ ^ 2)
  have hF : Integrable (Function.uncurry F) (volume.prod ν) := by
    refine (hH.sub hK).congr (Eventually.of_forall fun p => ?_)
    simp only [F, Function.uncurry, mul_one, Pi.sub_apply]; ring
  have hinner : ∀ x, ∫ ζ, F ζ x = w314126 ρ s W (y + L x) - c₀ * ‖x‖ ^ 2 := by
    intro x
    have h1 : Integrable (fun ζ => ρ ζ * W (y + L x + s • ζ)) := by
      simpa [mul_comm] using w550054.bdd_mul (hW.comp (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun ζ => w703229 (y + L x + s • ζ))
    simp only [F, mul_sub]
    rw [integral_sub (by simpa only [add_right_comm] using h1) (w550054.mul_const _), integral_mul_const,
      hρ.2.2.2.1, one_mul, w314126]
    simp only [add_right_comm]
  have hV : ∀ ζ, ρ ζ * ⨍ x in B, (W (y + s • ζ + L x) - c₀ * ‖x‖ ^ 2) =
      (volume.real B)⁻¹ * ∫ x, F ζ x ∂ν := by
    intro ζ
    rw [setAverage_eq, smul_eq_mul, integral_const_mul]; ring
  calc w314126 ρ s W y = ∫ ζ, ρ ζ * W (y + s • ζ) := rfl
    _ ≤ ∫ ζ, (volume.real B)⁻¹ * ∫ x, F ζ x ∂ν := by
        refine integral_mono ?_ (hF.integral_prod_left.const_mul _) fun ζ => ?_
        · simpa [mul_comm] using w550054.bdd_mul (hW.comp (by fun_prop)).aestronglyMeasurable
            (Eventually.of_forall fun ζ => w703229 (y + s • ζ))
        · rw [← hV]
          by_cases hζ : ζ ∈ tsupport ρ
          · exact mul_le_mul_of_nonneg_left (h ζ hζ) (hρ.2.1 ζ)
          · simp [image_eq_zero_of_notMem_tsupport hζ]
    _ = ⨍ x in B, (w314126 ρ s W (y + L x) - c₀ * ‖x‖ ^ 2) := by
        rw [integral_const_mul, integral_integral_swap hF, setAverage_eq, smul_eq_mul]
        simp only [hinner]; rfl

private lemma w480990 {d : ℕ} (hd : 0 < d) :
    0 < ⨍ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖x‖ ^ 2 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, fun h => by simpa using congrArg (fun v => v ⟨0, hd⟩) h⟩⟩
  have hB0 : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := measure_ball_pos _ _ one_pos
  rw [setAverage_eq, smul_eq_mul]
  refine mul_pos (inv_pos.mpr (ENNReal.toReal_pos hB0.ne' measure_ball_lt_top.ne)) ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => by positivity)
    (((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall)]
  refine hB0.trans_le (le_of_eq ?_)
  have : Function.support (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2) ∩ ball 0 1 = ball 0 1 \ {0} := by
    ext x; simp [and_comm]
  rw [this, measure_sdiff_null (measure_singleton 0)]


private def w250146 (M : Matrix (Fin n) (Fin n) ℂ) (p : Fin n × Fin 2) : v506607 n :=
  ![(1 : ℂ), I] p.2 • M p.1

private def w099053 (M : Matrix (Fin n) (Fin n) ℂ) : EuclideanSpace ℝ (Fin (n * 2)) →L[ℝ] v506607 n :=
  ∑ k, (EuclideanSpace.proj k).smulRight (w250146 M (finProdFinEquiv.symm k))

private lemma w690133 (M : Matrix (Fin n) (Fin n) ℂ) (k : Fin (n * 2)) :
    w099053 M (EuclideanSpace.single k 1) = w250146 M (finProdFinEquiv.symm k) := by
  simp [w099053]

private lemma w840606 (M : Matrix (Fin n) (Fin n) ℂ) (f : v506607 n → ℝ) (z : v506607 n) :
    ∑ k, fderiv ℝ (fderiv ℝ f) z (w099053 M (EuclideanSpace.single k 1)) (w099053 M (EuclideanSpace.single k 1)) =
      4 * ∑ j, w292380 f z (M j) := by
  simp only [w690133]
  rw [finProdFinEquiv.symm.sum_comp (fun p => fderiv ℝ (fderiv ℝ f) z (w250146 M p) (w250146 M p)),
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Fin.sum_univ_two, w250146, w292380]
  ring

private lemma w992847 (M : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℝ (Fin (n * 2))) :
    w099053 M x = Matrix.vecMul (fun j => (x (finProdFinEquiv (j, 0)) : ℂ) + x (finProdFinEquiv (j, 1)) * I) M := by
  simp only [w099053, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
  rw [← finProdFinEquiv.sum_comp]
  ext i
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, w250146, Matrix.vecMul, dotProduct, Finset.sum_apply,
    Complex.real_smul, add_mul, Finset.sum_add_distrib, mul_assoc, mul_comm I]

private lemma w294138 (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0) :
    ∃ P : v506607 n →L[ℝ] EuclideanSpace ℝ (Fin (n * 2)), (∀ x, P (w099053 M x) = x) ∧ ∀ z, w099053 M (P z) = z := by
  have hinj : Function.Injective (w099053 M : EuclideanSpace ℝ (Fin (n * 2)) →ₗ[ℝ] v506607 n) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have w573381 := congrArg (fun v => Matrix.vecMul v M⁻¹) ((w992847 M x).symm.trans hx)
    simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM), Matrix.vecMul_one,
      Matrix.zero_vecMul] at w573381
    ext k
    obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
    have h := congrFun w573381 j
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp at h0 h1
    fin_cases i <;> simpa
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n * 2))) = Module.finrank ℝ (v506607 n) := by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  have hbij : Function.Bijective (w099053 M : EuclideanSpace ℝ (Fin (n * 2)) →ₗ[ℝ] v506607 n) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
  let e := (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
  exact ⟨e.symm, fun x => e.symm_apply_apply x, fun z => e.apply_symm_apply z⟩


private lemma w250260 (w100873 : w187975) {Ω : Set (v506607 n)} {w : v506607 n → ℝ} {c : ℝ}
    (hw : w668776 Ω w) (w132038 : w171915 Ω c w) (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : 1 < c * ‖M.det‖ ^ 2) (z : v506607 n) {r : ℝ} (hr : 0 < r)
    (hz : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n * 2))) 1, z + r • w099053 M x ∈ Ω) :
    w z ≤ ⨍ x in ball (0 : EuclideanSpace ℝ (Fin (n * 2))) 1,
      (w (z + r • w099053 M x) - r ^ 2 * ‖x‖ ^ 2) := by
  have w557112 : M.det ≠ 0 := by
    intro h
    rw [h, norm_zero] at hM
    norm_num at hM
  obtain ⟨P, hPL, hLP⟩ := w294138 M w557112
  have hA : Continuous fun x : EuclideanSpace ℝ (Fin (n * 2)) => z + r • w099053 M x := by fun_prop
  obtain ⟨b, hb⟩ := hw.w350073 ((isCompact_closedBall 0 1).image hA)
    (by rintro _ ⟨x, hx, rfl⟩; exact hz x hx)
  have key := w100873 (n * 2) (fun x => w (z + r • w099053 M x) - r ^ 2 * ‖x‖ ^ 2) (-b - r ^ 2) ?_ ?_ ?_
  · simpa using key
  · have h1 : UpperSemicontinuousOn (fun x => w (z + r • w099053 M x)) (closedBall 0 1) :=
      hw.1.comp hA.continuousOn (fun x hx => hz x hx)
    have h2 : UpperSemicontinuousOn (fun x : EuclideanSpace ℝ (Fin (n * 2)) => -(r ^ 2 * ‖x‖ ^ 2))
        (closedBall 0 1) := (by fun_prop : Continuous _).continuousOn.upperSemicontinuousOn
    simpa [sub_eq_add_neg] using h1.add h2
  · intro x hx
    have h1 := abs_le.mp (hb _ ⟨x, hx, rfl⟩)
    have h2 : ‖x‖ ≤ 1 := by simpa using hx
    have h3 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    nlinarith [sq_nonneg r]
  · intro x₀ hx₀ ψ hψ hmax
    set K : v506607 n →L[ℝ] EuclideanSpace ℝ (Fin (n * 2)) := r⁻¹ • P with hK
    set a : EuclideanSpace ℝ (Fin (n * 2)) := -K z with ha
    have w266882 : ∀ x, a + K (z + r • w099053 M x) = x := by
      intro x
      simp [a, K, map_add, map_smul, hPL, smul_smul, hr.ne']
    have w022387 : ∀ z', z + r • w099053 M (a + K z') = z' := by
      intro z'
      simp [a, K, map_add, map_neg, map_smul, hLP, smul_smul, hr.ne']
    have hχ : ContDiff ℝ ∞ fun x => ψ x + r ^ 2 * ‖x‖ ^ 2 :=
      hψ.add (contDiff_const.mul (contDiff_norm_sq ℝ))
    have hΨ : ContDiff ℝ ∞ fun z' => ψ (a + K z') + r ^ 2 * ‖a + K z'‖ ^ 2 :=
      hχ.comp (contDiff_const.add K.contDiff)
    have hloc : IsLocalMax (w - fun z' => ψ (a + K z') + r ^ 2 * ‖a + K z'‖ ^ 2) (z + r • w099053 M x₀) := by
      have hg : ContinuousAt (fun z' => a + K z') (z + r • w099053 M x₀) := by fun_prop
      have w098429 : IsLocalMax ((fun x => w (z + r • w099053 M x) - r ^ 2 * ‖x‖ ^ 2) - ψ)
          (a + K (z + r • w099053 M x₀)) := by
        rw [w266882]; exact hmax
      have h := IsLocalMax.comp_continuous (g := fun z' => a + K z') w098429 hg
      have heq : (w - fun z' => ψ (a + K z') + r ^ 2 * ‖a + K z'‖ ^ 2) =
          ((fun x => w (z + r • w099053 M x) - r ^ 2 * ‖x‖ ^ 2) - ψ) ∘ (fun z' => a + K z') := by
        funext z'
        simp only [Pi.sub_apply, Function.comp_apply, w022387]
        ring
      rw [heq]
      exact h
    have w378194 := w132038 _ (hz x₀ (ball_subset_closedBall hx₀)) _ hΨ hloc M hM
    have hsum := w840606 M (fun z' => ψ (a + K z') + r ^ 2 * ‖a + K z'‖ ^ 2)
      (z + r • w099053 M x₀)
    have w220495 : ∀ k, fderiv ℝ (fderiv ℝ fun z' => ψ (a + K z') + r ^ 2 * ‖a + K z'‖ ^ 2)
        (z + r • w099053 M x₀) (w099053 M (EuclideanSpace.single k 1)) (w099053 M (EuclideanSpace.single k 1)) =
        r⁻¹ * r⁻¹ * (fderiv ℝ (fderiv ℝ ψ) x₀ (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) +
          2 * r ^ 2) := by
      intro k
      have h1 := w098034 (χ := fun x => ψ x + r ^ 2 * ‖x‖ ^ 2) a K
        (x := z + r • w099053 M x₀) (by rw [w266882]; exact hχ.contDiffAt.of_le (by norm_num))
        (w099053 M (EuclideanSpace.single k 1)) (w099053 M (EuclideanSpace.single k 1))
      have hKL : K (w099053 M (EuclideanSpace.single k 1)) = r⁻¹ • EuclideanSpace.single k 1 := by
        simp [K, hPL]
      rw [w266882, hKL] at h1
      rw [h1]
      have h2 := w429115 (f := ψ) (g := fun x => r ^ 2 * ‖x‖ ^ 2) (x := x₀)
        (hψ.contDiffAt.of_le (by norm_num))
        ((contDiff_const.mul (contDiff_norm_sq ℝ) :
          ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin (n * 2)) => r ^ 2 * ‖x‖ ^ 2).contDiffAt.of_le (by norm_num))
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
      simp only [map_smul, smul_apply, smul_eq_mul] at h2 ⊢
      rw [h2, w431332]
      simp
      ring
    simp_rw [w220495, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    have hS : 4 * (n : ℝ) ≤ r⁻¹ * r⁻¹ * (∑ k, fderiv ℝ (fderiv ℝ ψ) x₀ (EuclideanSpace.single k 1)
        (EuclideanSpace.single k 1)) + 4 * n := by
      have : r⁻¹ * r⁻¹ * ((∑ k : Fin (n * 2), fderiv ℝ (fderiv ℝ ψ) x₀ (EuclideanSpace.single k 1)
          (EuclideanSpace.single k 1)) + ∑ _k : Fin (n * 2), 2 * r ^ 2) = r⁻¹ * r⁻¹ * (∑ k,
          fderiv ℝ (fderiv ℝ ψ) x₀ (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)) + 4 * n := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        ring
      linarith
    have h0 : 0 ≤ r⁻¹ * r⁻¹ * ∑ k, fderiv ℝ (fderiv ℝ ψ) x₀ (EuclideanSpace.single k 1)
        (EuclideanSpace.single k 1) := by linarith
    exact (mul_nonneg_iff_of_pos_left (by positivity)).mp h0

theorem w822980 : w283975 := by
  intro _ w100873 n Ω w ρ c _ hw w132038 hρ s hs y w336925 M hM
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨b, hb⟩ := hw.w350073 (isCompact_closedBall y s) w336925
  set W := (closedBall y s).indicator w with w591657
  have w939007 : Measurable W := hw.w388808 isClosed_closedBall w336925
  have w055743 : 0 ≤ b := (abs_nonneg _).trans (hb y (mem_closedBall_self hs.le))
  have w703229 : ∀ z, |W z| ≤ b := by
    intro z
    by_cases hz : z ∈ closedBall y s
    · simpa [W, hz] using hb z hz
    · simpa [W, hz] using w055743
  obtain ⟨a₀, ha₁, w822570⟩ := exists_lt_subset_ball (isClosed_tsupport ρ) hρ.2.2.1
  set a := max a₀ 0 with ha
  have ha0 : 0 ≤ a := le_max_right _ _
  have w350689 : a < 1 := max_lt ha₁ one_pos
  have w538380 : tsupport ρ ⊆ ball 0 a := w822570.trans (ball_subset_ball (le_max_left _ _))
  have hsa : 0 < s * (1 - a) := by nlinarith
  set G := w314126 ρ s W with w281082
  have hG : ContDiff ℝ 3 G := w004354 hρ hs w939007 w703229
  have w752278 : ∀ y', dist y' y < s * (1 - a) → ∀ ζ ∈ tsupport ρ, y' + s • ζ ∈ ball y s := by
    intro y' hy' ζ hζ
    have w518035 : ‖ζ‖ < a := by simpa using w538380 hζ
    rw [mem_ball, dist_eq_norm]
    calc ‖y' + s • ζ - y‖ ≤ ‖y' - y‖ + ‖s • ζ‖ := by rw [add_sub_right_comm]; exact norm_add_le _ _
      _ ≤ ‖y' - y‖ + s * a := by
        rw [norm_smul, Real.norm_of_nonneg hs.le]; gcongr
      _ < s * (1 - a) + s * a := by rw [← dist_eq_norm]; linarith
      _ = s := by ring
  have w000881 : w314126 ρ s w =ᶠ[𝓝 y] G := by
    filter_upwards [ball_mem_nhds y hsa] with y' hy'
    simp only [G, w314126]
    congr 1
    funext ζ
    by_cases hζ : ζ ∈ tsupport ρ
    · simp [W, indicator_of_mem (ball_subset_closedBall (w752278 y' hy' ζ hζ))]
    · simp [image_eq_zero_of_notMem_tsupport hζ]
  have w052155 : ∀ v, w292380 (w314126 ρ s w) y v = w292380 G y v := by
    intro v
    simp only [w292380, w000881.fderiv.fderiv_eq]
  simp only [w052155]
  by_contra hlt
  push Not at hlt
  set L := w099053 M with hL
  have hD : Continuous (fderiv ℝ (fderiv ℝ G)) :=
    (hG.fderiv_right (m := 2) (by norm_num)).continuous_fderiv (by norm_num)
  set Φ : EuclideanSpace ℝ (Fin (n * 2)) → ℝ := fun x => ∑ k, fderiv ℝ (fderiv ℝ G) (y + L x)
    (L (EuclideanSpace.single k 1)) (L (EuclideanSpace.single k 1)) with hΦ
  have w120671 : Φ 0 = 4 * ∑ j, w292380 G y (M j) := by
    simp [Φ, L, w840606]
  have w140745 : Continuous Φ := by
    refine continuous_finsetSum _ fun k _ => ?_
    exact ((hD.comp (continuous_const.add L.continuous)).clm_apply continuous_const).clm_apply
      continuous_const
  set β : ℝ := (Φ 0 + 4 * n) / (8 * n) with hβ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have w195375 : β < 1 := by
    rw [hβ, div_lt_one (by positivity)]; linarith
  have w482036 : Φ 0 < 4 * n * β := by
    rw [hβ]; field_simp; linarith
  obtain ⟨δ, hδ, w567025⟩ : ∃ δ > 0, ∀ x, dist x 0 < δ → Φ x < 4 * n * β :=
    Metric.eventually_nhds_iff.mp (w140745.continuousAt.eventually (gt_mem_nhds w482036))
  set r := min (δ / 2) (s * (1 - a) / (2 * (‖L‖ + 1))) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have w975158 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n * 2))) 1, ‖r • L x‖ < s * (1 - a) := by
    intro x hx
    have hx1 : ‖x‖ ≤ 1 := by simpa using hx
    have h1 : ‖L x‖ ≤ ‖L‖ := by simpa using L.le_opNorm_of_le hx1
    have h2 : r ≤ s * (1 - a) / (2 * (‖L‖ + 1)) := min_le_right _ _
    have h3 : r * (2 * (‖L‖ + 1)) ≤ s * (1 - a) := by
      rwa [le_div_iff₀ (by positivity)] at h2
    rw [norm_smul, Real.norm_of_nonneg hr0.le]
    nlinarith [norm_nonneg (L x), norm_nonneg L]
  have w563147 : ∀ ζ ∈ tsupport ρ, W (y + s • ζ) ≤ ⨍ x in ball (0 : EuclideanSpace ℝ (Fin (n * 2))) 1,
      (W (y + s • ζ + (r • L) x) - r ^ 2 * ‖x‖ ^ 2) := by
    intro ζ hζ
    have w660186 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n * 2))) 1, y + s • ζ + r • L x ∈ ball y s := by
      intro x hx
      have := w752278 (y + r • L x) (by simpa [dist_eq_norm] using w975158 x hx) ζ hζ
      simpa [add_right_comm] using this
    have h1 := w250260 w100873 hw w132038 M hM (y + s • ζ) hr0
      (fun x hx => w336925 (ball_subset_closedBall (w660186 x hx)))
    have w537358 : W (y + s • ζ) = w (y + s • ζ) :=
      indicator_of_mem (ball_subset_closedBall (by simpa using w660186 0 (by simp))) w
    rw [w537358]
    refine h1.trans (le_of_eq ?_)
    refine setAverage_congr_fun measurableSet_ball (Eventually.of_forall fun x hx => ?_)
    simp only [smul_apply]
    congr 1
    exact (indicator_of_mem (ball_subset_closedBall (w660186 x (ball_subset_closedBall hx))) w).symm
  have w866331 := w473584 hρ w939007 w703229 (r • L) y w563147
  have w386037 : Continuous fun x : EuclideanSpace ℝ (Fin (n * 2)) => G (y + (r • L) x) :=
    hG.continuous.comp (by fun_prop)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n * 2))) 1).exists_bound_of_continuousOn
    ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin (n * 2)) => β * r ^ 2 * ‖x‖ ^ 2).sub
      w386037).continuousOn
  have w723378 := w100873 (n * 2) (fun x => β * r ^ 2 * ‖x‖ ^ 2 - G (y + (r • L) x)) (-C) ?_ ?_ ?_
  rotate_left
  · exact ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin (n * 2)) => β * r ^ 2 * ‖x‖ ^ 2).sub
      w386037).continuousOn.upperSemicontinuousOn
  · intro x hx
    have := hC x hx
    simp only [Pi.sub_apply, Real.norm_eq_abs] at this
    beta_reduce
    linarith [neg_abs_le (β * r ^ 2 * ‖x‖ ^ 2 - G (y + (r • L) x))]
  · intro x₀ hx₀ ψ hψ hmax
    have w091380 : ContDiffAt ℝ 2 (fun x => G (y + (r • L) x)) x₀ :=
      (hG.comp (contDiff_const.add (r • L).contDiff)).contDiffAt.of_le (by norm_num)
    have hQ : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin (n * 2)) => β * r ^ 2 * ‖x‖ ^ 2) x₀ :=
      ((contDiff_const.mul (contDiff_norm_sq ℝ) :
        ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin (n * 2)) => β * r ^ 2 * ‖x‖ ^ 2)).contDiffAt.of_le
        (by norm_num)
    have hu : ContDiffAt ℝ 2 (fun x => β * r ^ 2 * ‖x‖ ^ 2 - G (y + (r • L) x)) x₀ := hQ.sub w091380
    have w100110 : ContDiffAt ℝ 2 ψ x₀ := hψ.contDiffAt.of_le (by norm_num)
    have w220495 : ∀ k, fderiv ℝ (fderiv ℝ fun x => β * r ^ 2 * ‖x‖ ^ 2 - G (y + (r • L) x)) x₀
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) ≤
        fderiv ℝ (fderiv ℝ ψ) x₀ (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) := by
      intro k
      have h1 := w357254 (hu.sub w100110) hmax (EuclideanSpace.single k 1)
      have h2 := w761132 (f := fun x => β * r ^ 2 * ‖x‖ ^ 2 - G (y + (r • L) x)) (g := ψ)
        hu w100110 (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
      rw [h2] at h1
      linarith
    have w107972 : ∀ k, fderiv ℝ (fderiv ℝ fun x => β * r ^ 2 * ‖x‖ ^ 2 - G (y + (r • L) x)) x₀
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) =
        2 * β * r ^ 2 - r * r * fderiv ℝ (fderiv ℝ G) (y + L (r • x₀)) (L (EuclideanSpace.single k 1))
          (L (EuclideanSpace.single k 1)) := by
      intro k
      rw [w761132 hQ w091380, w431332,
        w098034 (χ := G) y (r • L) (hG.contDiffAt.of_le (by norm_num))]
      simp [map_smul]
      ring
    have w740289 : Φ (r • x₀) < 4 * n * β := by
      apply w567025
      have hx1 : ‖x₀‖ < 1 := by simpa using hx₀
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le]
      have : r ≤ δ / 2 := min_le_left _ _
      nlinarith [norm_nonneg x₀]
    have hsum : ∑ k, fderiv ℝ (fderiv ℝ fun x => β * r ^ 2 * ‖x‖ ^ 2 - G (y + (r • L) x)) x₀
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) = 4 * n * β * r ^ 2 - r * r * Φ (r • x₀) := by
      simp only [w107972, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Φ]
      push_cast
      ring
    have hpos : 0 ≤ ∑ k, fderiv ℝ (fderiv ℝ fun x => β * r ^ 2 * ‖x‖ ^ 2 - G (y + (r • L) x)) x₀
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) := by
      rw [hsum]
      nlinarith [mul_pos hr0 hr0]
    exact hpos.trans (Finset.sum_le_sum fun k _ => w220495 k)
  have hint : ∀ f : EuclideanSpace ℝ (Fin (n * 2)) → ℝ, Continuous f →
      IntegrableOn f (ball (0 : EuclideanSpace ℝ (Fin (n * 2))) 1) :=
    fun f hf => (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  have hsq : Continuous fun x : EuclideanSpace ℝ (Fin (n * 2)) => ‖x‖ ^ 2 := by fun_prop
  have hm := w480990 (d := n * 2) (by omega)
  simp only [setAverage_eq, smul_eq_mul] at w866331 w723378 hm
  rw [integral_sub (hint _ w386037) ((hint _ hsq).const_mul _), integral_const_mul] at w866331
  rw [integral_sub ((hint _ hsq).const_mul _) (hint _ w386037), integral_const_mul] at w723378
  simp only [map_zero, add_zero, norm_zero] at w723378
  have hpos := mul_pos (mul_pos hr0 hr0) hm
  nlinarith

end w439130.w772194
