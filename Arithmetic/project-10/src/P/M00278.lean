module
public import P.M22568

public section

namespace w387988

open MeasureTheory Complex Set

variable (L : PeriodPair)

private noncomputable def w015376 : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight L.ω₁ + imCLM.smulRight L.ω₂

private lemma w714465 (w : ℂ) :
    w015376 L w = (w.re : ℂ) * L.ω₁ + (w.im : ℂ) * L.ω₂ := by
  simp [w015376, Complex.real_smul]

private lemma w647757 : Function.Injective (w015376 L) := by
  intro a b h
  rw [w714465, w714465] at h
  have := LinearIndependent.pair_iff.1 L.indep (a.re - b.re) (a.im - b.im)
    (by simp only [Complex.real_smul]; push_cast; linear_combination h)
  exact Complex.ext (sub_eq_zero.1 this.1) (sub_eq_zero.1 this.2)

private lemma w767875 : Function.Surjective (w015376 L) :=
  (LinearMap.injective_iff_surjective (f := (w015376 L : ℂ →ₗ[ℝ] ℂ))).1 (w647757 L)

private lemma w476735 :
    (w015376 L).det = L.ω₁.re * L.ω₂.im - L.ω₂.re * L.ω₁.im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, w714465]

private lemma w933481 {w : ℂ} {m n : ℤ}
    (h : (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ = w015376 L w) : w.re = m ∧ w.im = n := by
  have : w = ⟨m, n⟩ := w647757 L (by rw [← h, w714465]; simp)
  rw [this]
  exact ⟨rfl, rfl⟩

private def w686665 : Set ℂ := {w | 0 < w.re ∧ w.re < 1 ∧ 0 < w.im ∧ w.im < 1 / 2}

private def w638649 : Set ℂ := {w | 0 ≤ w.re ∧ w.re ≤ 1 ∧ 0 ≤ w.im ∧ w.im ≤ 1 / 2}

private lemma w357300 : IsOpen w686665 :=
  (isOpen_lt continuous_const continuous_re).inter ((isOpen_lt continuous_re continuous_const).inter
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))

private lemma w039050 : volume.real w686665 = 1 / 2 := by
  have : w686665 = measurableEquivRealProd ⁻¹' (Ioo 0 1 ×ˢ Ioo 0 (1 / 2)) := by
    ext w
    simp [w686665, measurableEquivRealProd, and_assoc]
  rw [this, measureReal_def, volume_preserving_equiv_real_prod.measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private lemma w989489 : volume (w638649 \ w686665) = 0 := by
  have hsub : w638649 \ w686665 ⊆ measurableEquivRealProd ⁻¹'
      (({0, 1} : Set ℝ) ×ˢ univ ∪ univ ×ˢ ({0, 1 / 2} : Set ℝ)) := by
    rintro w ⟨⟨h1, h2, h3, h4⟩, h5⟩
    simp only [w686665, mem_ofPred_eq, not_and_or, not_lt] at h5
    simp only [measurableEquivRealProd, mem_preimage, mem_union, mem_prod, mem_insert_iff,
      mem_singleton_iff, mem_univ, and_true, true_and]
    rcases h5 with h | h | h | h
    · exact Or.inl (Or.inl (show w.re = 0 by linarith))
    · exact Or.inl (Or.inr (show w.re = 1 by linarith))
    · exact Or.inr (Or.inl (show w.im = 0 by linarith))
    · exact Or.inr (Or.inr (show w.im = 1 / 2 by linarith))
  refine measure_mono_null hsub ?_
  rw [volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod]
  refine measure_union_null ?_ ?_
  · rw [Measure.prod_prod, (Set.toFinite ({0, 1} : Set ℝ)).measure_zero, zero_mul]
  · rw [Measure.prod_prod, (Set.toFinite ({0, 1 / 2} : Set ℝ)).measure_zero, mul_zero]

private noncomputable def w847961 (W : WeierstrassCurve ℂ) (w : ℂ) : ℂ :=
  L.weierstrassP (w015376 L w) - W.b₂ / 12

private lemma w682335 {W : WeierstrassCurve ℂ} (hL : w266749 W L) {w : ℂ}
    (hw : w015376 L w ∉ L.lattice) :
    w526547 W (w847961 L W w) = L.derivWeierstrassP (w015376 L w) ^ 2 := by
  rw [L.derivWeierstrassP_sq _ hw, w847961, w526547, hL.1, hL.2]
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

private lemma w997122 (W : WeierstrassCurve ℂ) {w : ℂ}
    (hw : w015376 L w ∉ L.lattice) :
    HasFDerivAt (w847961 L W)
      ((L.derivWeierstrassP (w015376 L w) • ContinuousLinearMap.id ℝ ℂ).comp (w015376 L))
      w := by
  have hd : HasDerivAt L.weierstrassP (L.derivWeierstrassP (w015376 L w)) (w015376 L w) := by
    have := (L.differentiableOn_weierstrassP.differentiableAt
      (L.isClosed_lattice.isOpen_compl.mem_nhds hw)).hasDerivAt
    rwa [L.deriv_weierstrassP] at this
  have h2 := ((hd.hasFDerivAt.restrictScalars ℝ).comp w
    (w015376 L).hasFDerivAt).sub_const (W.b₂ / 12)
  exact h2.congr_fderiv (ContinuousLinearMap.ext fun x => by simp [mul_comm])

private lemma w338127 (p : ℂ) :
    |((p • ContinuousLinearMap.id ℝ ℂ).comp (w015376 L)).det| =
      ‖p‖ ^ 2 * |(w015376 L).det| := by
  have h : ((p • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ p :=
    LinearMap.ext fun x => by simp
  change |LinearMap.det (((p • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ∘ₗ
    (w015376 L : ℂ →ₗ[ℝ] ℂ))| = _
  rw [LinearMap.det_comp, h,
    ← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, abs_mul,
    abs_of_nonneg (by positivity)]

private lemma w209485 {w : ℂ} (hw : w ∈ w686665) : w015376 L w ∉ L.lattice := by
  intro h
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
  obtain ⟨-, hn⟩ := w933481 L hmn
  obtain ⟨-, -, h3, h4⟩ := hw
  rw [hn] at h3 h4
  have : (0 : ℤ) < n := by exact_mod_cast h3
  have : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
  omega

private lemma w758545 (hF : w513139) (W : WeierstrassCurve ℂ) :
    InjOn (w847961 L W) w686665 := by
  intro a ha b hb hab
  have he : L.weierstrassP (w015376 L a) = L.weierstrassP (w015376 L b) := by
    simpa [w847961] using hab
  have ha' := w209485 L ha
  have hb' := w209485 L hb
  obtain ⟨w350689, w158765, w773225, ha4⟩ := ha
  obtain ⟨hb1, hb2, w924906, w604278⟩ := hb
  rcases (hF L).2 _ ha' _ hb' he with h | h
  · rw [← map_sub] at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    obtain ⟨hm, hn⟩ := w933481 L hmn
    simp only [sub_re, sub_im] at hm hn
    have h1 : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
    have h2 : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
    have h3 : (-1 : ℤ) < n := by exact_mod_cast (by linarith : (-1 : ℝ) < n)
    have h4 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    have hm0 : m = 0 := by omega
    have w143865 : n = 0 := by omega
    subst hm0 w143865
    push_cast at hm hn
    exact Complex.ext (by linarith) (by linarith)
  · rw [← map_add] at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    obtain ⟨-, hn⟩ := w933481 L hmn
    simp only [add_im] at hn
    have h3 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
    have h4 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    omega

private lemma w272208 (hF : w513139) (W : WeierstrassCurve ℂ) :
    (w847961 L W '' w686665)ᶜ ⊆
      w847961 L W '' {w | w ∈ w638649 \ w686665 ∧ w015376 L w ∉ L.lattice} := by
  intro x hx
  obtain ⟨z, hz, hzx⟩ := (hF L).1 (x + W.b₂ / 12)
  obtain ⟨w, rfl⟩ := w767875 L z
  have key : ∀ v : ℂ, v ∈ w638649 → w015376 L v ∉ L.lattice →
      L.weierstrassP (w015376 L v) = L.weierstrassP (w015376 L w) →
      x ∈ w847961 L W '' {w | w ∈ w638649 \ w686665 ∧ w015376 L w ∉ L.lattice} := by
    intro v w573381 w013595 hvp
    have hxv : w847961 L W v = x := by rw [w847961, hvp, hzx]; ring
    exact ⟨v, ⟨⟨w573381, fun w910205 => hx ⟨v, w910205, hxv⟩⟩, w013595⟩, hxv⟩
  have hl : (⌊w.re⌋ : ℂ) * L.ω₁ + (⌊w.im⌋ : ℂ) * L.ω₂ ∈ L.lattice :=
    PeriodPair.mem_lattice.2 ⟨_, _, rfl⟩
  set u := w015376 L w - ((⌊w.re⌋ : ℂ) * L.ω₁ + (⌊w.im⌋ : ℂ) * L.ω₂) with hu
  have hpu : L.weierstrassP u = L.weierstrassP (w015376 L w) :=
    L.weierstrassP_sub_coe _ ⟨_, hl⟩
  have hnot : u ∉ L.lattice := fun h => hz (by simpa [hu] using L.lattice.add_mem h hl)
  have ha0 := Int.fract_nonneg w.re
  have w350689 := Int.fract_lt_one w.re
  have w055743 := Int.fract_nonneg w.im
  have hb1 := Int.fract_lt_one w.im
  by_cases hb : Int.fract w.im ≤ 1 / 2
  · have w573381 : w015376 L ⟨Int.fract w.re, Int.fract w.im⟩ = u := by
      rw [hu, w714465, w714465, ← Int.self_sub_floor, ← Int.self_sub_floor]
      push_cast
      ring
    refine key ⟨Int.fract w.re, Int.fract w.im⟩ ⟨ha0, w350689.le, w055743, hb⟩ ?_ ?_ <;> rw [w573381]
    · exact hnot
    · exact hpu
  · have hω : L.ω₁ + L.ω₂ ∈ L.lattice := L.lattice.add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice
    have w573381 : w015376 L ⟨1 - Int.fract w.re, 1 - Int.fract w.im⟩ = -u + (L.ω₁ + L.ω₂) := by
      rw [hu, w714465, w714465, ← Int.self_sub_floor, ← Int.self_sub_floor]
      push_cast
      ring
    refine key ⟨1 - Int.fract w.re, 1 - Int.fract w.im⟩
      ⟨show (0 : ℝ) ≤ 1 - Int.fract w.re by linarith, show 1 - Int.fract w.re ≤ (1 : ℝ) by linarith,
        show (0 : ℝ) ≤ 1 - Int.fract w.im by linarith,
        show 1 - Int.fract w.im ≤ (1 / 2 : ℝ) by linarith⟩ ?_ ?_ <;> rw [w573381]
    · intro h
      exact hnot (by simpa using L.lattice.sub_mem hω h)
    · rw [L.weierstrassP_add_coe (-u) ⟨_, hω⟩, L.weierstrassP_neg, hpu]

private lemma w635402 (W : WeierstrassCurve ℂ) :
    {x | w526547 W x = 0}.Finite := by
  let P : Cubic ℂ := ⟨4, W.b₂, 2 * W.b₄, W.b₆⟩
  refine (Polynomial.finite_setOfPred_isRoot
    (Cubic.ne_zero_of_a_ne_zero (P := P) (by norm_num))).subset fun x hx => ?_
  simp only [mem_ofPred_eq, Polynomial.IsRoot, Cubic.toPoly, P, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← hx.out, w526547]

private lemma w725473 (hF : w513139) {W : WeierstrassCurve ℂ}
    (hL : w266749 W L) :
    {w | w ∈ w686665 ∧ L.derivWeierstrassP (w015376 L w) = 0}.Finite := by
  refine Set.Finite.of_finite_image ((w635402 W).subset ?_)
    ((w758545 L hF W).mono fun w hw => hw.1)
  rintro _ ⟨w, ⟨w447218, hw0⟩, rfl⟩
  simp [w682335 L hL (w209485 L w447218), hw0]

theorem w093567 : w522717 := by
  intro hF W L hL
  have w532567 : volume (w847961 L W '' w686665)ᶜ = 0 :=
    measure_mono_null (w272208 L hF W)
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (fun w hw => (w997122 L W hw.2).differentiableAt.differentiableWithinAt)
        (measure_mono_null (fun w hw => hw.1) w989489))
  have h1 : ∫ x, ‖w526547 W x‖⁻¹ = ∫ x in w847961 L W '' w686665, ‖w526547 W x‖⁻¹ := by
    rw [← setIntegral_univ]
    exact setIntegral_congr_set (ae_eq_univ.2 w532567).symm
  rw [w019722, h1, integral_image_eq_integral_abs_det_fderiv_smul volume
    w357300.measurableSet
    (fun w hw => (w997122 L W (w209485 L hw)).hasFDerivWithinAt)
    (w758545 L hF W)]
  have w512847 := (w725473 L hF hL).measure_zero volume
  rw [setIntegral_congr_ae (g := fun _ => |(w015376 L).det|) w357300.measurableSet ?_]
  · rw [setIntegral_const, w039050, w584664, w476735, smul_eq_mul,
      show (L.ω₁ * (starRingEnd ℂ) L.ω₂).im = -(L.ω₁.re * L.ω₂.im - L.ω₂.re * L.ω₁.im) by
        simp [Complex.mul_im]; ring, abs_neg]
    ring
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 w512847] with w hw w447218
    have hp : L.derivWeierstrassP (w015376 L w) ≠ 0 := fun h => hw ⟨w447218, h⟩
    rw [w338127, w682335 L hL (w209485 L w447218), smul_eq_mul, norm_pow]
    field_simp

end w387988
