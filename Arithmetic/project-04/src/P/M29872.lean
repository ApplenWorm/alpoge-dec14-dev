import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace w439130.w772194

section w733139

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private lemma w237347 {g : ℂ → E} {h : ℂ → ℝ} (hh : IntegrableOn h (ball 0 1))
    (hle : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 ≤ h z) :
    IntegrableOn (fun z => ‖deriv g z‖ ^ 2) (ball 0 1) := by
  refine Integrable.mono' hh ((aestronglyMeasurable_deriv g _).norm.pow 2) ?_
  refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact hle z hz

omit [CompleteSpace E] in
private lemma w264264 (c : E) : w021741 (fun _ : ℂ => c) := by
  refine ⟨continuousOn_const, differentiableOn_const c, ?_⟩
  simp only [deriv_const', norm_zero]
  exact integrableOn_zero.congr_fun (fun z _ => by simp) measurableSet_ball

omit [CompleteSpace E] in
private lemma w021741.v998438 {f : ℂ → E} (hf : w021741 f) (L : E →L[ℂ] F) : w021741 (fun z => L (f z)) := by
  refine ⟨L.continuous.comp_continuousOn hf.1, L.differentiable.comp_differentiableOn hf.2.1, ?_⟩
  refine w237347 (hf.2.2.const_mul (‖L‖ ^ 2)) fun z hz => ?_
  have hd := (hf.2.1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have : HasDerivAt (fun w => L (f w)) (L (deriv f z)) z := L.hasFDerivAt.comp_hasDerivAt z hd
  rw [this.deriv, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2

private lemma w473024 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : c ≤ a + b) (hc : 0 ≤ c) :
    c ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma w021741.add {f g : ℂ → E} (hf : w021741 f) (hg : w021741 g) : w021741 (fun z => f z + g z) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩
  refine w237347 ((hf.2.2.const_mul 2).add (hg.2.2.const_mul 2)) fun z hz => ?_
  have hfz := hf.2.1.differentiableAt (isOpen_ball.mem_nhds hz)
  have w101753 := hg.2.1.differentiableAt (isOpen_ball.mem_nhds hz)
  rw [show deriv (fun w => f w + g w) z = deriv f z + deriv g z from (hfz.hasDerivAt.add w101753.hasDerivAt).deriv]
  exact w473024 (norm_nonneg _) (norm_nonneg _) (norm_add_le _ _) (norm_nonneg _)

private lemma w021741.v121055 {f g : ℂ → E} (hf : w021741 f) (hg : w021741 g) : w021741 (fun z => f z - g z) := by
  refine ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, ?_⟩
  refine w237347 ((hf.2.2.const_mul 2).add (hg.2.2.const_mul 2)) fun z hz => ?_
  have hfz := hf.2.1.differentiableAt (isOpen_ball.mem_nhds hz)
  have w101753 := hg.2.1.differentiableAt (isOpen_ball.mem_nhds hz)
  rw [show deriv (fun w => f w - g w) z = deriv f z - deriv g z from (hfz.hasDerivAt.sub w101753.hasDerivAt).deriv]
  exact w473024 (norm_nonneg _) (norm_nonneg _) (norm_sub_le _ _) (norm_nonneg _)

private lemma w021741.v047889 {f : ℂ → E} (hf : w021741 f) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    w021741 (fun z => f (r * z)) := by
  rcases hr1.eq_or_lt with rfl | hr1
  · simpa using hf
  set s : Set ℂ := (fun z => (r : ℂ) * z) ⁻¹' ball 0 1 with w333378
  have hs : IsOpen s := isOpen_ball.preimage (continuous_const.mul continuous_id)
  have hsub : closedBall (0 : ℂ) 1 ⊆ s := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    simp only [w333378, mem_preimage, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    nlinarith [norm_nonneg z]
  have hd : DifferentiableOn ℂ (fun z => f (r * z)) s :=
    hf.2.1.comp ((differentiable_const _).mul differentiable_id).differentiableOn fun z hz => hz
  refine ⟨hd.continuousOn.mono hsub, hd.mono (ball_subset_closedBall.trans hsub), ?_⟩
  have hc : ContinuousOn (deriv fun z => f (r * z)) (closedBall 0 1) :=
    ((hd.contDiffOn (n := 1) hs).continuousOn_deriv_of_isOpen hs le_rfl).mono hsub
  exact ((hc.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

end w733139

section Algebra

variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private lemma w021741.mul {f g : ℂ → A} (hf : w021741 f) (hg : w021741 g) : w021741 (fun z => f z * g z) := by
  refine ⟨hf.1.mul hg.1, hf.2.1.mul hg.2.1, ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf.1
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg.1
  refine w237347
    ((hf.2.2.const_mul (2 * K ^ 2)).add (hg.2.2.const_mul (2 * M ^ 2))) fun z hz => ?_
  have hfz := hf.2.1.differentiableAt (isOpen_ball.mem_nhds hz)
  have w101753 := hg.2.1.differentiableAt (isOpen_ball.mem_nhds hz)
  have w100591 := ball_subset_closedBall hz
  have w646646 : 0 ≤ M := (norm_nonneg _).trans (hM z w100591)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK z w100591)
  rw [show deriv (fun w => f w * g w) z = deriv f z * g z + f z * deriv g z from
    (hfz.hasDerivAt.mul w101753.hasDerivAt).deriv]
  have h1 : ‖deriv f z * g z‖ ≤ ‖deriv f z‖ * K :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hK z w100591) (norm_nonneg _))
  have h2 : ‖f z * deriv g z‖ ≤ M * ‖deriv g z‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hM z w100591) (norm_nonneg _))
  have := w473024 (mul_nonneg (norm_nonneg _) hK0) (mul_nonneg w646646 (norm_nonneg _))
    ((norm_add_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _)
  have e1 : (‖deriv f z‖ * K) ^ 2 = K ^ 2 * ‖deriv f z‖ ^ 2 := by ring
  have e2 : (M * ‖deriv g z‖) ^ 2 = M ^ 2 * ‖deriv g z‖ ^ 2 := by ring
  simp only [Pi.add_apply]
  linarith

private lemma w021741.inverse {f : ℂ → A} (hf : w021741 f) (hu : ∀ z ∈ closedBall (0 : ℂ) 1, IsUnit (f z)) :
    w021741 (fun z => Ring.inverse (f z)) := by
  have hcont : ContinuousOn (fun z => Ring.inverse (f z)) (closedBall 0 1) := fun z hz => by
    obtain ⟨u, hu'⟩ := hu z hz
    have := NormedRing.inverse_continuousAt u
    rw [hu'] at this
    exact this.comp_continuousWithinAt (hf.1 z hz)
  have w197245 : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (fun w => Ring.inverse (f w))
      (-(Ring.inverse (f z) * deriv f z * Ring.inverse (f z))) z := fun z hz => by
    obtain ⟨u, hu'⟩ := hu z (ball_subset_closedBall hz)
    have hd := (hf.2.1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h0 := hasFDerivAt_ringInverse (𝕜 := ℂ) u
    rw [← Ring.inverse_unit u, hu'] at h0
    exact (h0.comp_hasDerivAt z hd).congr_deriv (by simp [ContinuousLinearMap.mulLeftRight_apply])
  refine ⟨hcont, fun z hz => (w197245 z hz).differentiableAt.differentiableWithinAt, ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont
  refine w237347 (hf.2.2.const_mul (M ^ 4)) fun z hz => ?_
  have w100591 := ball_subset_closedBall hz
  have w646646 : 0 ≤ M := (norm_nonneg _).trans (hM z w100591)
  rw [(w197245 z hz).deriv, norm_neg]
  have h : ‖Ring.inverse (f z) * deriv f z * Ring.inverse (f z)‖ ≤ M * ‖deriv f z‖ * M := by
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hM z w100591) (norm_nonneg _))) (hM z w100591) (norm_nonneg _) ?_)
    exact mul_nonneg w646646 (norm_nonneg _)
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [h', sq_nonneg M, sq_nonneg (‖deriv f z‖)]

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
private lemma w765360 {p q : A} (hp : p * p = p) (hq : q * q = q) :
    q * (q * p + (1 - q) * (1 - p)) = (q * p + (1 - q) * (1 - p)) * p := by
  have hq' : q * (1 - q) = 0 := by rw [mul_sub, mul_one, hq, sub_self]
  have hp' : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]
  have h1 : q * ((1 - q) * (1 - p)) = 0 := by rw [← mul_assoc, hq', zero_mul]
  have h2 : (1 - q) * (1 - p) * p = 0 := by rw [mul_assoc, hp', mul_zero]
  rw [mul_add, h1, add_mul, h2, ← mul_assoc, hq, mul_assoc, hp]

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
private lemma w948296 {p q : A} (hp : p * p = p) :
    q * p + (1 - q) * (1 - p) = 1 - (p - q) * (p + p - 1) := by
  have : (p - q) * (p + p - 1) = p * p + p * p - p - q * p - q * p + q := by noncomm_ring
  rw [this, hp]
  noncomm_ring

omit [NormedAlgebra ℂ A] in
private lemma w068294 {p q : A} (hp : p * p = p) {K : ℝ} (hK : 2 * ‖p‖ + ‖(1 : A)‖ ≤ K)
    (hpq : ‖p - q‖ * K < 1) : IsUnit (q * p + (1 - q) * (1 - p)) := by
  rw [w948296 hp]
  have hle : ‖(p - q) * (p + p - 1)‖ < 1 := by
    refine lt_of_le_of_lt ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) hpq
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_add_le p p]
  exact ⟨Units.oneSub _ hle, Units.val_oneSub _ hle⟩

private def w521317 (T : ℕ → ℂ → A) : ℕ → ℂ → A
  | 0 => fun _ => 1
  | i + 1 => fun z => T i z * w521317 T i z

private theorem w313843 (P : ℂ → A) (hP : w021741 P)
    (w759487 : ∀ z ∈ closedBall (0 : ℂ) 1, P z * P z = P z) :
    ∃ U W : ℂ → A, w021741 U ∧ w021741 W ∧ ∀ z ∈ closedBall (0 : ℂ) 1, W z * U z = 1 ∧ P z * U z = U z * P 0 := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hP.1
  set K : ℝ := 2 * |M| + ‖(1 : A)‖ + 1 with w347109
  have hK : 0 < K := by positivity
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hP.1) (1 / K) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm0 : (0 : ℝ) < m := (by positivity : (0 : ℝ) < 1 / δ).trans hm
  have w708879 : 1 / (m : ℝ) < δ := by
    rw [div_lt_iff₀ hm0]; rw [div_lt_iff₀ hδ] at hm; linarith
  set t : ℕ → ℝ := fun i => min (i / m) 1 with w467053
  have w846707 : ∀ i, 0 ≤ t i := fun i => le_min (by positivity) zero_le_one
  have w038255 : ∀ i, t i ≤ 1 := fun i => min_le_right _ _
  have w100025 : ∀ i, |t (i + 1) - t i| ≤ 1 / m := fun i => by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simp only [sub_self, abs_zero]
    rw [max_le_iff]
    refine ⟨le_of_eq ?_, by positivity⟩
    rw [← sub_div, Nat.cast_succ, add_sub_cancel_left, abs_of_pos (by positivity)]
  have hmem : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, (t i : ℂ) * z ∈ closedBall (0 : ℂ) 1 := fun i z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (w846707 i)]
    nlinarith [w846707 i, w038255 i, norm_nonneg z]
  set Q : ℕ → ℂ → A := fun i z => P (t i * z) with w282223
  set T : ℕ → ℂ → A := fun i z => Q (i + 1) z * Q i z + (1 - Q (i + 1) z) * (1 - Q i z)
  have w541546 : ∀ i, w021741 (Q i) := fun i => hP.v047889 (w846707 i) (w038255 i)
  have w778897 : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, Q i z * Q i z = Q i z := fun i z hz => w759487 _ (hmem i z hz)
  have w405384 : ∀ i, w021741 (T i) := fun i =>
    ((w541546 (i + 1)).mul (w541546 i)).add
      (((w264264 1).v121055 (w541546 (i + 1))).mul ((w264264 1).v121055 (w541546 i)))
  have w935882 : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, IsUnit (T i z) := fun i z hz => by
    refine w068294 (w778897 i z hz) (K := K) ?_ ?_
    · have := hM _ (hmem i z hz)
      simp only [w282223, w347109]
      linarith [le_abs_self M]
    · have hd : dist ((t (i + 1) : ℂ) * z) (t i * z) < δ := by
        rw [dist_eq_norm, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [mem_closedBall_zero_iff] at hz
        calc |t (i + 1) - t i| * ‖z‖ ≤ 1 / m * 1 :=
              mul_le_mul (w100025 i) hz (norm_nonneg _) (by positivity)
          _ < δ := by rw [mul_one]; exact w708879
      have := hunif _ (hmem (i + 1) z hz) _ (hmem i z hz) hd
      rw [dist_eq_norm, ← norm_neg, neg_sub] at this
      calc ‖Q i z - Q (i + 1) z‖ * K < 1 / K * K := mul_lt_mul_of_pos_right this hK
        _ = 1 := by field_simp
  have hchain : ∀ i, w021741 (w521317 T i) ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
      IsUnit (w521317 T i z) ∧ Q i z * w521317 T i z = w521317 T i z * P 0 := by
    intro i
    induction i with
    | zero =>
      refine ⟨w264264 1, fun z _ => ⟨isUnit_one, ?_⟩⟩
      simp [w521317, w282223, w467053]
    | succ i ih =>
      refine ⟨(w405384 i).mul ih.1, fun z hz => ⟨(w935882 i z hz).mul (ih.2 z hz).1, ?_⟩⟩
      simp only [w521317]
      rw [← mul_assoc, w765360 (w778897 i z hz) (w778897 (i + 1) z hz), mul_assoc, (ih.2 z hz).2,
        mul_assoc]
  refine ⟨w521317 T m, fun z => Ring.inverse (w521317 T m z), (hchain m).1,
    (hchain m).1.inverse fun z hz => ((hchain m).2 z hz).1, fun z hz => ⟨?_, ?_⟩⟩
  · exact Ring.inverse_mul_cancel _ ((hchain m).2 z hz).1
  · have h := ((hchain m).2 z hz).2
    have htm : t m = 1 := by simp [w467053, hm0.ne']
    simpa [w282223, htm] using h

end Algebra

theorem w516553 : v684548 := by
  intro N P hP w759487
  let _ : NormedRing (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedAlgebra
  have : CompleteSpace (Matrix (Fin N) (Fin N) ℂ) := FiniteDimensional.complete ℂ _
  let e : (Fin N → Fin N → ℂ) →L[ℂ] Matrix (Fin N) (Fin N) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℂ).toLinearMap
  let e' : Matrix (Fin N) (Fin N) ℂ →L[ℂ] (Fin N → Fin N → ℂ) :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℂ).symm.toLinearMap
  obtain ⟨U, W, hU, hW, h⟩ := w313843 (fun z => e (P z)) (hP.v998438 e) w759487
  exact ⟨fun z => e' (U z), fun z => e' (W z), hU.v998438 e', hW.v998438 e', h⟩

end w439130.w772194
