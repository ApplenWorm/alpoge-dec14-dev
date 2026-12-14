import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder ComplexConjugate

namespace w439130.w772194

variable {N : ℕ}

private lemma w524542 (v : v506607 N) : w142498 v ≤ N * ‖v‖ ^ 2 := by
  unfold w142498
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

private lemma w984436 (u v : v506607 N) (h : u ⬝ᵥ v = 1) : 1 ≤ w142498 u * w142498 v := by
  have h1 : (1 : ℝ) ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
    calc (1 : ℝ) = ‖u ⬝ᵥ v‖ := by simp [h]
      _ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
        unfold dotProduct; exact (norm_sum_le _ _).trans (le_of_eq (by simp))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)
  have h3 : 0 ≤ ∑ i, ‖u i‖ * ‖v i‖ := Finset.sum_nonneg fun i _ => by positivity
  unfold w142498; nlinarith

private lemma w124187 (c : ℂ) (v : v506607 N) : w142498 (c • v) = ‖c‖ ^ 2 * w142498 v := by
  simp [w142498, Finset.mul_sum, mul_pow]

private lemma w525099 {E : Type} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : ContinuousOn f (closedBall 0 1)) : IntegrableOn f (ball 0 1) :=
  (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private lemma w416640 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) :=
  w525099 (hf.deriv.continuousOn.norm.pow 2)

private lemma w300980 {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) {K : ℝ}
    (h : ∀ z ∈ sphere (0 : ℂ) 1, ‖f z‖ ≤ K) : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ K := by
  intro z hz
  have hd : DiffContOnCl ℂ f (ball 0 1) := by
    refine ⟨fun w hw => (hf w (ball_subset_closedBall hw)).differentiableAt.differentiableWithinAt, ?_⟩
    rw [closure_ball 0 one_ne_zero]; exact fun w hw => (hf w hw).continuousAt.continuousWithinAt
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (fun w hw => h w ?_) ?_
  · rwa [frontier_ball 0 one_ne_zero] at hw
  · rwa [closure_ball 0 one_ne_zero]

private lemma w960627 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {c : ℂ → ℂ} {f : ℂ → E}
    {a b A B : ℝ} (hc : AnalyticOnNhd ℂ c (closedBall 0 1)) (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (hca : ∀ z ∈ closedBall (0 : ℂ) 1, ‖c z‖ ≤ a) (hfb : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ b)
    (hA : ∫ z in ball (0 : ℂ) 1, ‖deriv c z‖ ^ 2 ≤ A) (hB : ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ B) :
    ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => c z • f z) z‖ ^ 2 ≤ 2 * (b ^ 2 * A + a ^ 2 * B) := by
  have ha : 0 ≤ a := (norm_nonneg _).trans (hca 0 (mem_closedBall_self zero_le_one))
  have hb : 0 ≤ b := (norm_nonneg _).trans (hfb 0 (mem_closedBall_self zero_le_one))
  have hi := ((w416640 hc).const_mul (b ^ 2)).add ((w416640 hf).const_mul (a ^ 2))
  calc ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => c z • f z) z‖ ^ 2
      ≤ ∫ z in ball (0 : ℂ) 1, 2 * (b ^ 2 * ‖deriv c z‖ ^ 2 + a ^ 2 * ‖deriv f z‖ ^ 2) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) (hi.const_mul 2)
          ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_))
        have hz' := ball_subset_closedBall hz
        dsimp only
        have hd : deriv (fun z => c z • f z) z = c z • deriv f z + deriv c z • f z :=
          ((hc z hz').differentiableAt.hasDerivAt.smul (hf z hz').differentiableAt.hasDerivAt).deriv
        rw [hd]
        have h1 := norm_add_le (c z • deriv f z) (deriv c z • f z)
        rw [norm_smul, norm_smul] at h1
        have h2 := mul_le_mul_of_nonneg_right (hca z hz') (norm_nonneg (deriv f z))
        have h3 := mul_le_mul_of_nonneg_left (hfb z hz') (norm_nonneg (deriv c z))
        have h4 := norm_nonneg (c z • deriv f z + deriv c z • f z)
        have h5 := pow_le_pow_left₀ h4 (h1.trans (add_le_add h2 h3)) 2
        nlinarith [sq_nonneg (a * ‖deriv f z‖ - ‖deriv c z‖ * b)]
    _ = 2 * ((b ^ 2 * ∫ z in ball (0 : ℂ) 1, ‖deriv c z‖ ^ 2) + a ^ 2 * ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2) := by
        rw [integral_const_mul, integral_add ((w416640 hc).const_mul _)
          ((w416640 hf).const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ 2 * (b ^ 2 * A + a ^ 2 * B) := by
        nlinarith [mul_le_mul_of_nonneg_left hA (sq_nonneg b), mul_le_mul_of_nonneg_left hB (sq_nonneg a)]

private lemma w456572 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f g : ℂ → E} {A B : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hg : AnalyticOnNhd ℂ g (closedBall 0 1))
    (hA : ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ A) (hB : ∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 ≤ B) :
    ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => f z + g z) z‖ ^ 2 ≤ 2 * (A + B) := by
  have hi := (w416640 hf).add (w416640 hg)
  calc ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => f z + g z) z‖ ^ 2
      ≤ ∫ z in ball (0 : ℂ) 1, 2 * (‖deriv f z‖ ^ 2 + ‖deriv g z‖ ^ 2) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) (hi.const_mul 2)
          ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_))
        have hz' := ball_subset_closedBall hz
        dsimp only
        have hd : deriv (fun z => f z + g z) z = deriv f z + deriv g z :=
          ((hf z hz').differentiableAt.hasDerivAt.add (hg z hz').differentiableAt.hasDerivAt).deriv
        rw [hd]
        have h1 := norm_add_le (deriv f z) (deriv g z)
        have h5 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖deriv f z‖ - ‖deriv g z‖)]
    _ = 2 * ((∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2) + ∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2) := by
        rw [integral_const_mul, integral_add (w416640 hf) (w416640 hg)]
    _ ≤ 2 * (A + B) := by linarith

private lemma w337859 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (P : E →L[ℂ] F) (hP : ‖P‖ ≤ 1) {f : ℂ → E} {A : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hA : ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ A) :
    ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => P (f z)) z‖ ^ 2 ≤ A := by
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity)
    (w416640 hf) ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_))) hA
  have hd := (hf z (ball_subset_closedBall hz)).differentiableAt.hasDerivAt
  dsimp only
  have hd' : deriv (fun z => P (f z)) z = P (deriv f z) := (P.hasFDerivAt.comp_hasDerivAt z hd).deriv
  rw [hd']
  have h1 : ‖P (deriv f z)‖ ≤ ‖deriv f z‖ :=
    (P.le_opNorm _).trans (by nlinarith [norm_nonneg (deriv f z), norm_nonneg P])
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

private lemma w974306 {η : ℂ → ℂ} {K : ℝ} (hη : AnalyticOnNhd ℂ η (closedBall 0 1))
    (hK : ∀ z ∈ closedBall (0 : ℂ) 1, ‖exp (η z)‖ ≤ K) :
    ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => exp (η z)) z‖ ^ 2 ≤ K ^ 2 * ∫ z in ball (0 : ℂ) 1, ‖deriv η z‖ ^ 2 := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity)
    ((w416640 hη).const_mul _) ((ae_restrict_iff' measurableSet_ball).2
      (Eventually.of_forall fun z hz => ?_))
  have hz' := ball_subset_closedBall hz
  dsimp only
  rw [((hη z hz').differentiableAt.hasDerivAt.cexp).deriv, norm_mul, mul_pow]
  gcongr
  exact hK z hz'


private lemma w011211 (hL : w104547) {X : ℂ → v506607 N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (h0 : ∀ z ∈ sphere (0 : ℂ) 1, X z ≠ 0) :
    ∃ η : ℂ → ℂ, AnalyticOnNhd ℂ η (closedBall 0 1) ∧ ∀ z ∈ sphere (0 : ℂ) 1, w142498 (exp (η z) • X z) = 1 := by
  have hsum : ∀ z, ∑ i, conj (X z i) * X z i = (w142498 (X z) : ℂ) := by
    intro z; simp [w142498, Complex.conj_mul']
  have hpos : ∀ z ∈ sphere (0 : ℂ) 1, 0 < w142498 (X z) := by
    intro z hz
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (h0 z hz)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun j _ => sq_nonneg ‖X z j‖)
      (Finset.mem_univ i))
  have hf : AnalyticOnNhd ℝ (fun z => -Complex.log (∑ i, conj (X z i) * X z i)) (sphere 0 1) := by
    intro z hz
    have w861617 : AnalyticAt ℝ X z := (hX z (sphere_subset_closedBall hz)).restrictScalars
    have hs : AnalyticAt ℝ (fun t => ∑ i, conj (X t i) * X t i) z := by
      refine Finset.analyticAt_fun_sum _ fun i _ => ?_
      have hi : AnalyticAt ℝ (fun t => X t i) z :=
        ((ContinuousLinearMap.proj i : v506607 N →L[ℝ] ℂ).analyticAt _).comp w861617
      exact (((conjCLE : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).analyticAt _ |>.comp hi).mul hi
    have hmem : (∑ i, conj (X z i) * X z i) ∈ slitPlane := by
      rw [hsum]; exact ofReal_mem_slitPlane.mpr (hpos z hz)
    exact (AnalyticAt.comp (g := Complex.log) (f := fun t => ∑ i, conj (X t i) * X t i)
      (analyticAt_clog hmem).restrictScalars hs).neg
  obtain ⟨a, b, ha, hb, hab⟩ := hL _ hf
  refine ⟨fun z => (1 / 2 : ℂ) * (a z + b z), fun z hz => analyticAt_const.mul ((ha z hz).add (hb z hz)),
    fun z hz => ?_⟩
  have h1 := congrArg Complex.re (hab z hz)
  rw [hsum, ← Complex.ofReal_log (hpos z hz).le] at h1
  simp only [neg_re, ofReal_re, add_re, Complex.star_def, conj_re] at h1
  have h2 : w142498 (exp ((1 / 2 : ℂ) * (a z + b z)) • X z)
      = Real.exp ((a z).re + (b z).re) * w142498 (X z) := by
    simp only [w142498, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, Complex.norm_exp]
    congr 1
    rw [← Real.exp_nat_mul]; congr 1; simp
  rw [h2, ← h1, Real.exp_neg, Real.exp_log (hpos z hz)]
  exact inv_mul_cancel₀ (hpos z hz).ne'


private lemma w504357 {Y : ℂ → v506607 N} {h : ℂ → ℂ} {z : ℂ} (hY : AnalyticAt ℂ Y z)
    (hh : AnalyticAt ℂ h z) (w597482 : Y z ≠ 0) :
    ContDiffAt ℝ 1 (fun t => Complex.log (∑ i, conj (Y t i) * Y t i) * h t) z ∧
    w117638 (fun t => Complex.log (∑ i, conj (Y t i) * Y t i) * h t) z 1 =
      h z * ((∑ i, Y z i * conj (deriv Y z i)) / (w142498 (Y z) : ℂ)) := by
  have hwz : ∑ i, conj (Y z i) * Y z i = (w142498 (Y z) : ℂ) := by simp [w142498, Complex.conj_mul']
  have hpos : 0 < w142498 (Y z) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 w597482
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩
  have w295790 : ∑ i, conj (Y z i) * Y z i ∈ slitPlane := by rw [hwz]; exact ofReal_mem_slitPlane.2 hpos
  have w413901 : ∀ i, AnalyticAt ℂ (fun t => Y t i) z := fun i =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt _).comp hY
  have w659072 : ∀ i, AnalyticAt ℝ (fun t => conj (Y t i)) z := fun i => by
    simpa [Function.comp_def] using ((conjCLE : ℂ →L[ℝ] ℂ).analyticAt _).comp ((w413901 i).restrictScalars (𝕜 := ℝ))
  have hwa : AnalyticAt ℝ (fun t => ∑ i, conj (Y t i) * Y t i) z :=
    Finset.analyticAt_fun_sum _ fun i _ => (w659072 i).fun_mul ((w413901 i).restrictScalars (𝕜 := ℝ))
  refine ⟨((((analyticAt_clog w295790).restrictScalars (𝕜 := ℝ)).comp (f := fun t => ∑ i, conj (Y t i) * Y t i) hwa).mul
    (hh.restrictScalars (𝕜 := ℝ))).contDiffAt, ?_⟩
  have w179044 : ∀ i, HasFDerivAt (fun t => Y t i)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv Y z i)).restrictScalars ℝ) z := fun i =>
    ((hasDerivAt_pi.1 hY.differentiableAt.hasDerivAt) i).hasFDerivAt.restrictScalars ℝ
  have hcf : ∀ i, HasFDerivAt (fun t => conj (Y t i)) ((conjCLE : ℂ →L[ℝ] ℂ).comp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv Y z i)).restrictScalars ℝ)) z := fun i => by
    simpa [Function.comp_def] using (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z (w179044 i)
  have hw := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hcf i).fun_mul (w179044 i)
  have w463900 := (hasStrictDerivAt_log w295790).hasDerivAt.comp_hasFDerivAt z hw
  have hhf := (hh.differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ
  have hg : HasFDerivAt (fun t => Complex.log (∑ i, conj (Y t i) * Y t i) * h t) _ z := w463900.fun_mul hhf
  unfold w117638
  rw [hg.fderiv]
  simp [hwz]
  have e1 : ∑ x, (conj (Y z x) * deriv Y z x + Y z x * conj (deriv Y z x)) =
      (∑ x, conj (Y z x) * deriv Y z x) + ∑ x, Y z x * conj (deriv Y z x) := Finset.sum_add_distrib
  have e2 : ∑ x, (conj (Y z x) * (I * deriv Y z x) + -(Y z x * (I * conj (deriv Y z x)))) =
      I * (∑ x, conj (Y z x) * deriv Y z x) - I * ∑ x, Y z x * conj (deriv Y z x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]; congr 1; ext; ring
  rw [e1, e2]
  linear_combination ((log (w142498 (Y z) : ℂ) * deriv h z + h z * (w142498 (Y z) : ℂ)⁻¹ *
    ((∑ x, conj (Y z x) * deriv Y z x) - ∑ x, Y z x * conj (deriv Y z x))) / 2) * I_sq


private lemma w086785 : Continuous (w142498 : v506607 N → ℝ) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

private lemma w584023 {v : v506607 N} (w573381 : v ≠ 0) : 0 < w142498 v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 w573381
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma w914070 (c a : ℂ) (x v : v506607 N) (hc : c ≠ 0) (hx : x ≠ 0) :
    w142498 v / w142498 x = w142498 (c • (a • x + v)) / w142498 (c • x) + ‖a‖ ^ 2 -
      2 * (a * ((∑ i, (c • x) i * conj ((c • (a • x + v)) i)) / (w142498 (c • x) : ℂ))).re := by
  set S := ∑ i, x i * conj (a * x i + v i)
  have hsum : ∑ i, (c • x) i * conj ((c • (a • x + v)) i) = ((‖c‖ ^ 2 : ℝ) : ℂ) * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, map_mul]
    rw [show c * x i * (conj c * conj (a * x i + v i)) = (c * conj c) * (x i * conj (a * x i + v i)) by ring,
      Complex.mul_conj']
    push_cast; ring
  have key : w142498 v = w142498 (a • x + v) + ‖a‖ ^ 2 * w142498 x - 2 * (a * S).re := by
    simp only [w142498, S, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
    ring
  have w009678 : (0 : ℝ) < ‖c‖ ^ 2 := by positivity
  have hx2 := w584023 hx
  have w795422 : (a * (((‖c‖ ^ 2 : ℝ) : ℂ) * S / ((‖c‖ ^ 2 * w142498 x : ℝ) : ℂ))).re = (a * S).re / w142498 x := by
    rw [show a * (((‖c‖ ^ 2 : ℝ) : ℂ) * S / ((‖c‖ ^ 2 * w142498 x : ℝ) : ℂ)) = a * S / (w142498 x : ℂ) by
      push_cast; field_simp]
    exact Complex.div_ofReal_re _ _
  rw [w124187, w124187, hsum, w795422, mul_div_mul_left _ _ w009678.ne', key]
  field_simp

private lemma w044264 (hG : w010338) {X : ℂ → v506607 N} {η : ℂ → ℂ}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0)
    (hη : AnalyticOnNhd ℂ η (closedBall 0 1)) (h1 : ∀ z ∈ sphere (0 : ℂ) 1, w142498 (exp (η z) • X z) = 1) :
    w075430 X = w075430 (fun z => exp (η z) • X z) + ∫ z in ball (0 : ℂ) 1, ‖deriv η z‖ ^ 2 := by
  set Y : ℂ → v506607 N := fun z => exp (η z) • X z with w850221
  have w817816 : AnalyticOnNhd ℂ Y (closedBall 0 1) := fun z hz => ((hη z hz).cexp).smul (hX z hz)
  have w597482 : ∀ z ∈ closedBall (0 : ℂ) 1, Y z ≠ 0 := fun z hz => smul_ne_zero (exp_ne_zero _) (h0 z hz)
  have w879496 : ∀ z ∈ closedBall (0 : ℂ) 1, deriv Y z = exp (η z) • (deriv η z • X z + deriv X z) := by
    intro z hz
    have w237852 := (hη z hz).differentiableAt
    rw [show Y = (fun z => exp (η z)) • X from rfl, deriv_smul w237852.cexp (hX z hz).differentiableAt,
      deriv_cexp w237852, smul_add, smul_smul, add_comm]
  set r : ℂ → ℂ := fun z => (∑ i, Y z i * conj (deriv Y z i)) / (w142498 (Y z) : ℂ) with hr
  have w167635 : ∀ z ∈ closedBall (0 : ℂ) 1, w142498 (deriv X z) / w142498 (X z) =
      w142498 (deriv Y z) / w142498 (Y z) + ‖deriv η z‖ ^ 2 - 2 * (deriv η z * r z).re := by
    intro z hz
    simp only [hr, w879496 z hz]
    exact w914070 _ _ _ _ (exp_ne_zero _) (h0 z hz)
  set g : ℂ → ℂ := fun t => Complex.log (∑ i, conj (Y t i) * Y t i) * deriv η t with hg
  have hdb : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 g z ∧ w117638 g z 1 = deriv η z * r z :=
    fun z hz => w504357 (w817816 z hz) (hη.deriv z hz) (w597482 z hz)
  have w645889 : Real.circleAverage (fun z => g z * z) 0 1 = 0 := by
    refine Real.circleAverage_const_on_circle fun z hz => ?_
    rw [abs_one] at hz
    have hs : ∑ i, conj (Y z i) * Y z i = ((w142498 (Y z) : ℝ) : ℂ) := by
      simp [w142498, Complex.conj_mul']
    simp only [hg, hs]
    rw [show w142498 (Y z) = 1 from h1 z hz]
    simp
  have w579418 : ∫ z in ball (0 : ℂ) 1, deriv η z * r z = 0 := by
    rw [← setIntegral_congr_fun measurableSet_ball fun z hz => (hdb z (ball_subset_closedBall hz)).2,
      hG.2 g fun z hz => (hdb z hz).1, w645889, mul_zero]
  have w776505 := w817816.continuousOn
  have w981415 : ∀ z ∈ closedBall (0 : ℂ) 1, w142498 (Y z) ≠ 0 := fun z hz => (w584023 (w597482 z hz)).ne'
  have cF : ContinuousOn (fun z => w142498 (deriv Y z) / w142498 (Y z)) (closedBall 0 1) :=
    (w086785.comp_continuousOn w817816.deriv.continuousOn).div (w086785.comp_continuousOn w776505) w981415
  have cG : ContinuousOn (fun z => ‖deriv η z‖ ^ 2) (closedBall 0 1) := hη.deriv.continuousOn.norm.pow 2
  have cH : ContinuousOn (fun z => deriv η z * r z) (closedBall 0 1) := by
    refine hη.deriv.continuousOn.mul (ContinuousOn.div ?_ ?_ fun z hz => by exact_mod_cast w981415 z hz)
    · exact continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn w776505).mul
        (Complex.continuous_conj.comp_continuousOn ((continuous_apply i).comp_continuousOn w817816.deriv.continuousOn))
    · exact Complex.continuous_ofReal.comp_continuousOn (w086785.comp_continuousOn w776505)
  have w768789 := w525099 cF
  have w882648 := w525099 cG
  have w487898 := w525099 cH
  have iR := w525099 (Complex.continuous_re.comp_continuousOn cH)
  have w795422 : ∫ z in ball (0 : ℂ) 1, (deriv η z * r z).re = 0 := by
    have := integral_re w487898
    simp only [RCLike.re_to_complex] at this
    rw [this, w579418, Complex.zero_re]
  calc w075430 X = ∫ z in ball (0 : ℂ) 1,
        (w142498 (deriv Y z) / w142498 (Y z) + ‖deriv η z‖ ^ 2 - 2 * (deriv η z * r z).re) :=
      setIntegral_congr_fun measurableSet_ball fun z hz => w167635 z (ball_subset_closedBall hz)
    _ = w075430 Y + ∫ z in ball (0 : ℂ) 1, ‖deriv η z‖ ^ 2 := by
      rw [integral_sub, integral_add, integral_const_mul, w795422]
      · simp [w075430]
      all_goals first | exact w768789 | exact w882648 | exact w768789.add w882648 | exact iR.const_mul 2


private lemma w909421 {k : ℕ} {F L : Fin k → v506607 N}
    (h : ∀ a b, L a ⬝ᵥ F b = if a = b then 1 else 0) : LinearIndependent ℂ F := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have := congrArg (fun v => L a ⬝ᵥ v) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

theorem w795285 : w502795 := by
  intro hG hC hL N n C T
  set K : ℝ := Real.sqrt N * T with w423438
  set E₀ : ℝ := N ^ 2 * T ^ 3 with w636585
  set T' : ℝ := max T (max (K * T) (max (2 * (T ^ 2 * (K ^ 2 * E₀) + K ^ 2 * T))
    (max (T + (K + 1) * T) (2 * (T + 2 * (T ^ 2 * (K ^ 2 * E₀) + (K + 1) ^ 2 * T)))))) with hT'
  refine ⟨T', ?_⟩
  intro X B L hF
  obtain ⟨hfr, w755456, w287275, w836084⟩ := hF
  have w333658 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hT : 0 ≤ T := (norm_nonneg _).trans (w755456.2.1 0 w333658)
  have hK2 : K ^ 2 = N * T ^ 2 := by
    rw [w423438, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hK : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) hT
  have w825584 : sphere (0 : ℂ) 1 ⊆ closedBall (0 : ℂ) 1 := sphere_subset_closedBall
  have w966046 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := fun z hz => (hfr z hz).1.1.1
  have w637352 : ∀ z ∈ closedBall (0 : ℂ) 1, L z 0 ⬝ᵥ X z = 1 := fun z hz => by
    simpa using (hfr z hz).2 0 0
  have w974735 : ∀ z ∈ closedBall (0 : ℂ) 1, w142498 (X z) ≤ N * T ^ 2 := fun z hz =>
    (w524542 _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (w755456.2.1 z hz) 2) (Nat.cast_nonneg _))
  have w800715 : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ N * T ^ 2 * w142498 (X z) := fun z hz => by
    refine (w984436 _ _ (w637352 z hz)).trans ?_
    refine mul_le_mul_of_nonneg_right ((w524542 _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ 0).trans (w836084.2.1 z hz)) 2) (Nat.cast_nonneg _)))
      (Finset.sum_nonneg fun _ _ => by positivity)
  have hpos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < w142498 (X z) := fun z hz => by
    have := w800715 z hz
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) (sq_nonneg T)]
  obtain ⟨η, hη, h1⟩ := w011211 hL w755456.1 fun z hz => w966046 z (w825584 hz)
  have w841986 : ∀ z ∈ sphere (0 : ℂ) 1, ‖exp (η z)‖ ^ 2 * w142498 (X z) = 1 := fun z hz => by
    rw [← w124187]; exact h1 z hz
  have w877566 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖exp (η z)‖ ≤ K := by
    refine w300980 (f := fun z => exp (η z)) (fun z hz => (hη z hz).cexp) fun z hz => ?_
    have h2 := w841986 z hz
    have h3 := w800715 z (w825584 hz)
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hK two_ne_zero).1 ?_
    rw [hK2]
    by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_right hc (hpos z (w825584 hz))]
  have w785725 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖exp (-η z)‖ ≤ K := by
    refine w300980 (f := fun z => exp (-η z)) (fun z hz => (hη z hz).neg.cexp) fun z hz => ?_
    have h2 := w841986 z hz
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hK two_ne_zero).1 ?_
    rw [hK2, Complex.exp_neg, norm_inv, inv_pow]
    rw [inv_eq_of_mul_eq_one_left (by rw [mul_comm]; exact h2)]
    exact w974735 z (w825584 hz)
  have w841737 := w044264 hG w755456.1 w966046 hη h1
  have w741553 : 0 ≤ ∫ z in ball (0 : ℂ) 1, ‖deriv η z‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ => by positivity
  have w509267 : 0 ≤ w075430 (fun z => exp (η z) • X z) :=
    setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (by unfold w142498; positivity) (by unfold w142498; positivity)
  have w669738 : w075430 X ≤ E₀ := by
    have hint : IntegrableOn (fun z => ‖deriv X z‖ ^ 2) (ball (0 : ℂ) 1) :=
      w525099 (w755456.1.deriv.continuousOn.norm.pow 2)
    calc w075430 X ≤ ∫ z in ball (0 : ℂ) 1, ((N : ℝ) ^ 2 * T ^ 2) * ‖deriv X z‖ ^ 2 := by
          refine integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_ball fun z _ => ?_)
            (hint.const_mul _) (ae_restrict_of_forall_mem measurableSet_ball fun z hz => ?_)
          · exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
              (Finset.sum_nonneg fun _ _ => by positivity)
          · have hp := hpos z (ball_subset_closedBall hz)
            have hl := w800715 z (ball_subset_closedBall hz)
            have hd := w524542 (deriv X z)
            rw [div_le_iff₀ hp]
            nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ N * ‖deriv X z‖ ^ 2)]
      _ = (N : ℝ) ^ 2 * T ^ 2 * ∫ z in ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2 := integral_const_mul _ _
      _ ≤ (N : ℝ) ^ 2 * T ^ 2 * T := mul_le_mul_of_nonneg_left w755456.2.2 (by positivity)
      _ = E₀ := by rw [w636585]; ring
  have hDE : ∫ z in ball (0 : ℂ) 1, ‖deriv η z‖ ^ 2 ≤ E₀ := by linarith
  have c1 : T ≤ T' := le_max_left _ _
  have c2 : K * T ≤ T' := (le_max_left _ _).trans (le_max_right _ _)
  have w915672 : 2 * (T ^ 2 * (K ^ 2 * E₀) + K ^ 2 * T) ≤ T' :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have w905775 : T + (K + 1) * T ≤ T' :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have w383179 : 2 * (T + 2 * (T ^ 2 * (K ^ 2 * E₀) + (K + 1) ^ 2 * T)) ≤ T' :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  let Q : (Fin (n + 1) → v506607 N) →L[ℂ] (Fin (n + 1) → v506607 N) :=
    (ContinuousLinearMap.single ℂ (fun _ : Fin (n + 1) => v506607 N) 0).comp (ContinuousLinearMap.proj 0)
  have w715335 : ∀ v a, Q v a = if a = 0 then v 0 else 0 := fun v a => by
    by_cases ha : a = 0 <;> simp [Q, ha]
  have hQ : ‖Q‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound Q zero_le_one fun v => by
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun a => ?_
    rw [w715335]
    split_ifs with ha
    · subst ha; exact norm_le_pi_norm v 0
    · simp
  have w060381 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ a b, (L z + (exp (-η z) - 1) • Q (L z)) a ⬝ᵥ
      (Fin.cons (exp (η z) • X z) (B z) : Fin (n + 1) → v506607 N) b = if a = b then 1 else 0 := by
    intro z hz a b
    have hd := (hfr z hz).2
    have e1 : exp (η z) * exp (-η z) = 1 := by rw [← Complex.exp_add]; simp
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
    · have h0 : L z 0 + (exp (-η z) - 1) • L z 0 = exp (-η z) • L z 0 := by rw [sub_smul, one_smul]; abel
      simp [w715335, h0, smul_dotProduct, dotProduct_smul, w637352 z hz, e1]
    · have := hd 0 j.succ
      simp [(Fin.succ_ne_zero j).symm] at this
      simp [w715335, smul_dotProduct, this, (Fin.succ_ne_zero j).symm]
    · have := hd i.succ 0
      simp at this
      simp [w715335, dotProduct_smul, this]
    · simpa [w715335] using hd i.succ j.succ
  have hframe : ∀ z ∈ closedBall (0 : ℂ) 1,
      C.w012146 (exp (η z) • X z) (Fin.cons (exp (η z) • X z) (B z)) := by
    intro z hz
    have hy := (hfr z hz).1
    have w890153 := ((hC N n C).2.2 (X z) hy.1).1 (exp (η z)) (Complex.exp_ne_zero _)
    refine ⟨w890153.1, fun a => ?_, w909421 (w060381 z hz)⟩
    refine Fin.cases ?_ (fun i => ?_) a
    · intro j
      have := w890153.2 (X z) (by simpa using hy.2.1 0) j
      simp only [Fin.cons_zero] at this ⊢
      rw [dotProduct_smul, this, smul_zero]
    · simpa using w890153.2 _ (hy.2.1 i.succ)
  have hm1 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖exp (-η z) - 1‖ ≤ K + 1 := fun z hz =>
    (norm_sub_le _ _).trans (by rw [norm_one]; linarith [w785725 z hz])
  have w928854 : AnalyticOnNhd ℂ (fun z => Q (L z)) (closedBall 0 1) := fun z hz =>
    (Q.analyticAt _).comp (w836084.1 z hz)
  have hc : AnalyticOnNhd ℂ (fun z => exp (-η z) - 1) (closedBall 0 1) := fun z hz =>
    (hη z hz).neg.cexp.sub analyticAt_const
  have hdc : ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => exp (-η z) - 1) z‖ ^ 2 ≤ K ^ 2 * E₀ := by
    simp only [deriv_sub_const]
    refine (w974306 (η := fun z => -η z) (fun z hz => (hη z hz).neg) w785725).trans ?_
    refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ hDE) (sq_nonneg K)
    congr 1; funext z; rw [show (fun z => -η z) = -η from rfl, deriv.neg, norm_neg]
  refine ⟨η, fun z => L z + (exp (-η z) - 1) • Q (L z), hη,
    ⟨fun z hz => ⟨hframe z hz, w060381 z hz⟩, ⟨fun z hz => (hη z hz).cexp.smul (w755456.1 z hz), fun z hz => ?_, ?_⟩,
      ⟨w287275.1, fun z hz => (w287275.2.1 z hz).trans c1, w287275.2.2.trans c1⟩,
      ⟨fun z hz => (w836084.1 z hz).add ((hc z hz).smul (w928854 z hz)), fun z hz => ?_, ?_⟩⟩, h1, by linarith⟩
  · rw [norm_smul]
    exact (mul_le_mul (w877566 z hz) (w755456.2.1 z hz) (norm_nonneg _) hK).trans c2
  · refine (w960627 (fun z hz => (hη z hz).cexp) w755456.1 w877566 w755456.2.1 ?_ w755456.2.2).trans w915672
    exact (w974306 hη w877566).trans (mul_le_mul_of_nonneg_left hDE (sq_nonneg K))
  · refine (norm_add_le _ _).trans (le_trans ?_ w905775)
    rw [norm_smul]
    gcongr
    · exact w836084.2.1 z hz
    · exact hm1 z hz
    · exact (Q.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hQ).trans (w836084.2.1 z hz))
  · refine (w456572 w836084.1 (fun z hz => (hc z hz).smul (w928854 z hz)) w836084.2.2
      (w960627 hc w928854 hm1 (fun z hz => (Q.le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hQ).trans (w836084.2.1 z hz))) hdc
        (w337859 Q hQ w836084.1 w836084.2.2))).trans w383179

end w439130.w772194
