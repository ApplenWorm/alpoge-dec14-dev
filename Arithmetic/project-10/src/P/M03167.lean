module
public import P.M62182

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup Set Filter
open scoped MatrixGroups ModularForm ENNReal ComplexConjugate


private noncomputable def w791036 (h : ℝ) (b : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, b n * Function.Periodic.qParam h z ^ n

private lemma w402819 (h : ℝ) (b : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    ‖b n * Function.Periodic.qParam h z ^ n‖ = ‖b n‖ * rexp (-2 * π * z.im / h) ^ n := by
  rw [norm_mul, norm_pow, Function.Periodic.norm_qParam]

private lemma w382482 (h : ℝ) (b : ℕ → ℂ) (n : ℕ) :
    Continuous fun z : ℂ => b n * Function.Periodic.qParam h z ^ n := by
  unfold Function.Periodic.qParam
  fun_prop

private lemma w751105 {g : ℍ → ℂ} {h : ℝ} {b : ℕ → ℂ} (hh : 0 < h)
    (hg : ∀ τ : ℍ, HasSum (fun n : ℕ => b n * Function.Periodic.qParam h τ ^ n) (g τ))
    {y : ℝ} (hy : 0 < y) :
    Summable (fun n : ℕ => ‖b n‖ * rexp (-2 * π * y / h) ^ n) := by
  set s := rexp (-2 * π * (y / 2) / h) with hs
  have hs0 : 0 ≤ s := (exp_pos _).le
  have hs1 : s < 1 := by
    rw [hs, ← exp_zero]
    refine exp_lt_exp.mpr ?_
    have : 0 < 2 * π * (y / 2) / h := by positivity
    rw [neg_mul, neg_mul, neg_div]
    linarith
  have hsq : rexp (-2 * π * y / h) = s * s := by
    rw [hs, ← exp_add]
    congr 1
    ring
  let τ₀ : ℍ := ⟨(y / 2 : ℝ) * Complex.I, by simp [hy]⟩
  have ht : Tendsto (fun n : ℕ => ‖b n‖ * s ^ n) atTop (nhds 0) := by
    have := ((hg τ₀).summable.tendsto_atTop_zero).norm
    simp only [norm_zero] at this
    refine this.congr fun n => ?_
    rw [w402819]
    simp [τ₀, hs]
  have w000881 : ∀ᶠ n in atTop, ‖b n‖ * s ^ n ≤ 1 :=
    ht.eventually (ge_mem_nhds zero_lt_one)
  refine Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one hs0 hs1) ?_
  filter_upwards [w000881] with n hn
  rw [hsq, mul_pow, ← mul_assoc, Real.norm_of_nonneg (by positivity)]
  calc ‖b n‖ * s ^ n * s ^ n ≤ 1 * s ^ n := by gcongr
    _ = s ^ n := one_mul _

private lemma w375508 {h : ℝ} {b : ℕ → ℂ} (hh : 0 < h) {Y : ℝ}
    (hs : Summable (fun n : ℕ => ‖b n‖ * rexp (-2 * π * Y / h) ^ n)) :
    ContinuousOn (w791036 h b) {z : ℂ | Y ≤ z.im} := by
  refine continuousOn_tsum (fun n => (w382482 h b n).continuousOn) hs ?_
  intro n z hz
  rw [w402819]
  have h1 : -2 * π * z.im ≤ -2 * π * Y := by
    have : Y ≤ z.im := hz
    nlinarith [pi_pos]
  have h2 : rexp (-2 * π * z.im / h) ≤ rexp (-2 * π * Y / h) :=
    exp_le_exp.mpr (div_le_div_of_nonneg_right h1 hh.le)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le h2 n) (norm_nonneg _)

private lemma w273769 {h : ℝ} (hh : 0 < h) (b : ℕ → ℂ) (y : ℝ) (m n : ℕ) :
    ∫ x in (0 : ℝ)..h, b m * Function.Periodic.qParam h (x + y * Complex.I) ^ m *
        conj (b n * Function.Periodic.qParam h (x + y * Complex.I) ^ n) =
      if m = n then ((h * (‖b m‖ * rexp (-2 * π * y / h) ^ m) ^ 2 : ℝ) : ℂ) else 0 := by
  set t := rexp (-2 * π * y / h) with ht
  have w767044 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hq : ∀ x : ℝ, Function.Periodic.qParam h (x + y * Complex.I) =
      (t : ℂ) * Complex.exp (2 * π * Complex.I / h * x) := by
    intro x
    rw [Function.Periodic.qParam, ht, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (2 * π * y / h) * Complex.I_sq
  have hc : ∀ x : ℝ, conj (Complex.exp (2 * π * Complex.I / h * x)) =
      Complex.exp (-(2 * π * Complex.I / h) * x) := by
    intro x
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  have w728137 : ∀ x : ℝ, b m * Function.Periodic.qParam h (x + y * Complex.I) ^ m *
        conj (b n * Function.Periodic.qParam h (x + y * Complex.I) ^ n) =
      b m * conj (b n) * (t : ℂ) ^ (m + n) *
        Complex.exp (((m : ℂ) - n) * (2 * π * Complex.I / h) * x) := by
    intro x
    rw [hq]
    simp only [map_mul, map_pow, hc, Complex.conj_ofReal, mul_pow]
    have he : Complex.exp (2 * π * Complex.I / h * x) ^ m *
        Complex.exp (-(2 * π * Complex.I / h) * x) ^ n =
        Complex.exp (((m : ℂ) - n) * (2 * π * Complex.I / h) * x) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      ring
    rw [pow_add]
    linear_combination (b m * conj (b n) * (t : ℂ) ^ m * (t : ℂ) ^ n) * he
  simp_rw [w728137]
  rw [intervalIntegral.integral_const_mul]
  split_ifs with hmn
  · subst hmn
    simp only [sub_self, zero_mul, Complex.exp_zero, intervalIntegral.integral_const, sub_zero,
      Complex.real_smul, mul_one]
    rw [Complex.mul_conj']
    push_cast
    ring
  · have hc0 : ((m : ℂ) - n) * (2 * π * Complex.I / h) ≠ 0 := by
      refine mul_ne_zero ?_ ?_
      · rw [sub_ne_zero]
        exact_mod_cast hmn
      · have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
        simp [this, w767044, Complex.I_ne_zero]
    rw [integral_exp_mul_complex hc0]
    have hch : ((m : ℂ) - n) * (2 * π * Complex.I / h) * (h : ℝ) =
        (((m : ℤ) - n : ℤ) : ℂ) * (2 * π * Complex.I) := by
      push_cast
      field_simp
    rw [hch, Complex.exp_int_mul_two_pi_mul_I]
    simp

private lemma w135281 {h : ℝ} (hh : 0 < h) {b : ℕ → ℂ} {y : ℝ}
    (hs : Summable (fun n : ℕ => ‖b n‖ * rexp (-2 * π * y / h) ^ n)) :
    HasSum (fun n : ℕ => h * (‖b n‖ * rexp (-2 * π * y / h) ^ n) ^ 2)
      (∫ x in (0 : ℝ)..h, ‖w791036 h b (x + y * Complex.I)‖ ^ 2) := by
  set t := rexp (-2 * π * y / h) with ht
  set u : ℕ → ℝ → ℂ := fun n x => b n * Function.Periodic.qParam h (x + y * Complex.I) ^ n with hu
  have hnorm : ∀ n x, ‖u n x‖ = ‖b n‖ * t ^ n := by
    intro n x
    simp only [hu]
    rw [w402819, ht]
    simp
  have hcu : ∀ n, Continuous (u n) := fun n => (w382482 h b n).comp (by fun_prop)
  have hsn : ∀ x, Summable fun n => ‖u n x‖ := fun x => by simpa only [hnorm] using hs
  have w890153 : ∀ x, Summable fun n => ‖conj (u n x)‖ := fun x => by
    simpa only [Complex.norm_conj] using hsn x
  have hlim : ∀ x : ℝ, HasSum (fun p : ℕ × ℕ => u p.1 x * conj (u p.2 x))
      (((‖w791036 h b (x + y * Complex.I)‖ ^ 2 : ℝ)) : ℂ) := by
    intro x
    have h1 := summable_mul_of_summable_norm (hsn x) (w890153 x)
    convert h1.hasSum using 1
    rw [← tsum_mul_tsum_of_summable_norm (hsn x) (w890153 x), ← Complex.conj_tsum]
    push_cast
    rw [← Complex.mul_conj']
    rfl
  have hs' : Summable fun n => ‖‖b n‖ * t ^ n‖ := by
    simpa only [Real.norm_eq_abs] using hs.abs
  have w700477 : Summable fun p : ℕ × ℕ => (‖b p.1‖ * t ^ p.1) * (‖b p.2‖ * t ^ p.2) :=
    summable_mul_of_summable_norm hs' hs'
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := h)
    (F := fun (p : ℕ × ℕ) x => u p.1 x * conj (u p.2 x))
    (f := fun x => (((‖w791036 h b (x + y * Complex.I)‖ ^ 2 : ℝ)) : ℂ))
    (fun p _ => (‖b p.1‖ * t ^ p.1) * (‖b p.2‖ * t ^ p.2))
    (fun p => ((hcu p.1).mul (Complex.continuous_conj.comp (hcu p.2))).aestronglyMeasurable)
    (fun p => Eventually.of_forall fun x _ => by rw [norm_mul, Complex.norm_conj, hnorm, hnorm])
    (Eventually.of_forall fun x _ => w700477) intervalIntegrable_const
    (Eventually.of_forall fun x _ => hlim x)
  have w107972 : ∀ p : ℕ × ℕ, ∫ x in (0 : ℝ)..h, u p.1 x * conj (u p.2 x) =
      if p.1 = p.2 then ((h * (‖b p.1‖ * t ^ p.1) ^ 2 : ℝ) : ℂ) else 0 :=
    fun p => w273769 hh b y p.1 p.2
  simp only [w107972, intervalIntegral.integral_ofReal] at hint
  rw [← Complex.hasSum_ofReal]
  have hinj : Function.Injective fun n : ℕ => (n, n) := fun a c hac => congrArg Prod.fst hac
  rw [← hinj.hasSum_iff] at hint
  · simpa [Function.comp_def] using hint
  · rintro ⟨p, q⟩ hpq
    have : p ≠ q := by
      rintro rfl
      exact hpq ⟨p, rfl⟩
    simp [this]

private lemma w430990 (h y : ℝ) (b : ℕ → ℂ) (n : ℕ) :
    h * (‖b n‖ * rexp (-2 * π * y / h) ^ n) ^ 2 = h * ‖b n‖ ^ 2 * rexp (-4 * π * n * y / h) := by
  rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
  have : ((n * 2 : ℕ) : ℝ) * (-2 * π * y / h) = -4 * π * n * y / h := by
    push_cast
    ring
  rw [this]
  ring

private lemma w020620 {h : ℝ} (hh : 0 < h) {b : ℕ → ℂ} (w055743 : b 0 = 0) (Y : ℝ) (n : ℕ) :
    ∫⁻ y in Ici Y, ENNReal.ofReal (h * (‖b n‖ * rexp (-2 * π * y / h) ^ n) ^ 2) =
      ENNReal.ofReal (h ^ 2 * ‖b n‖ ^ 2 * rexp (-4 * π * n * Y / h) / (4 * π * n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [w055743]
  set k : ℝ := 4 * π * n / h with hk
  have w532320 : 0 < k := by positivity
  have w354342 : ∀ y : ℝ, -4 * π * n * y / h = -k * y := fun y => by
    rw [hk]
    ring
  simp_rw [w430990, w354342]
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -k < 0)]
    congr 1
    rw [hk]
    field_simp
  · exact (exp_neg_integrableOn_Ioi Y w532320).const_mul _
  · exact Eventually.of_forall fun y => mul_nonneg (by positivity) (exp_pos _).le

theorem w350191 : w127040 := by
  intro g h Y b hh hY w055743 hg
  have hsY := w751105 hh hg hY
  set P : Set (ℝ × ℝ) := Ico 0 h ×ˢ Ici Y with hP
  have w022361 : MeasurableSet P := measurableSet_Ico.prod measurableSet_Ici
  have himage : ((↑) : ℍ → ℂ) '' v815277 h Y = Complex.measurableEquivRealProd ⁻¹' P := by
    ext z
    simp only [mem_image, mem_preimage, Complex.measurableEquivRealProd_apply, hP, mem_prod, mem_Ico,
      mem_Ici, v815277, mem_ofPred_eq]
    constructor
    · rintro ⟨τ, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨z, lt_of_lt_of_le hY h3⟩, ⟨h1, h2, h3⟩, rfl⟩
  set Φ : ℝ × ℝ → ℝ≥0∞ := fun p => ‖w791036 h b (p.1 + p.2 * Complex.I)‖ₑ ^ 2 with hΦ
  have w749115 : w570503 g (v815277 h Y) = ∫⁻ p in P, Φ p := by
    rw [w570503, himage, ← Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding]
    refine setLIntegral_congr_fun (Complex.measurableEquivRealProd.measurable w022361) ?_
    intro z hz
    have w588651 : 0 < z.im := lt_of_lt_of_le hY hz.2
    simp only [hΦ, Complex.measurableEquivRealProd_apply, Complex.re_add_im]
    rw [ofComplex_apply_of_im_pos w588651, ← (hg ⟨z, w588651⟩).tsum_eq]
    rfl
  have h1 : ContinuousOn (w791036 h b) {z : ℂ | Y ≤ z.im} := w375508 hh hsY
  have hcont : ContinuousOn Φ P := by
    have h2 : ContinuousOn (fun p : ℝ × ℝ => w791036 h b (p.1 + p.2 * Complex.I)) P :=
      h1.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I).continuousOn
        (fun p hp => by simpa using hp.2)
    exact ((ENNReal.continuous_pow 2).comp continuous_enorm).comp_continuousOn h2
  have w706694 : ∀ y ∈ Ici Y, ∫⁻ x in Ico 0 h, Φ (x, y) =
      ENNReal.ofReal (∑' n : ℕ, h * (‖b n‖ * rexp (-2 * π * y / h) ^ n) ^ 2) := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hY hy
    have hc : Continuous fun x : ℝ => w791036 h b (x + y * Complex.I) :=
      h1.comp_continuous (by fun_prop) (fun x => by simpa using hy)
    rw [(w135281 hh (w751105 hh hg hy0)).tsum_eq,
      intervalIntegral.integral_of_le hh.le, Measure.restrict_congr_set Ico_ae_eq_Ioc,
      ofReal_integral_eq_lintegral_ofReal]
    · refine lintegral_congr fun x => ?_
      simp only [hΦ]
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    · exact (hc.norm.pow 2).integrableOn_Ioc
    · exact Eventually.of_forall fun x => sq_nonneg _
  have w137697 : w570503 g (v815277 h Y) =
      ∑' n : ℕ, ENNReal.ofReal (h ^ 2 * ‖b n‖ ^ 2 * rexp (-4 * π * n * Y / h) / (4 * π * n)) := by
    rw [w749115, hP, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm _ ?_]
    · rw [setLIntegral_congr_fun measurableSet_Ici w706694]
      have hsum : ∀ y ∈ Ici Y,
          ENNReal.ofReal (∑' n : ℕ, h * (‖b n‖ * rexp (-2 * π * y / h) ^ n) ^ 2) =
            ∑' n : ℕ, ENNReal.ofReal (h * (‖b n‖ * rexp (-2 * π * y / h) ^ n) ^ 2) :=
        fun y hy => ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          (w135281 hh (w751105 hh hg (lt_of_lt_of_le hY hy))).summable
      have hmeas : ∀ n : ℕ, AEMeasurable
          (fun y : ℝ => ENNReal.ofReal (h * (‖b n‖ * rexp (-2 * π * y / h) ^ n) ^ 2))
          (volume.restrict (Ici Y)) := fun n =>
        (ENNReal.continuous_ofReal.comp (by fun_prop :
          Continuous fun y : ℝ => h * (‖b n‖ * rexp (-2 * π * y / h) ^ n) ^ 2)).measurable.aemeasurable
      rw [setLIntegral_congr_fun measurableSet_Ici hsum, lintegral_tsum hmeas]
      exact tsum_congr fun n => w020620 hh w055743 Y n
    · rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hcont.aemeasurable w022361
  refine ⟨w137697, ?_⟩
  rw [w137697, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)]
  · exact ENNReal.ofReal_ne_top
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((w135281 hh hsY).summable.mul_left (h / (4 * π)))
    rw [w430990]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [w055743]
    calc h ^ 2 * ‖b n‖ ^ 2 * rexp (-4 * π * n * Y / h) / (4 * π * n)
        ≤ h ^ 2 * ‖b n‖ ^ 2 * rexp (-4 * π * n * Y / h) / (4 * π) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hn))
      _ = h / (4 * π) * (h * ‖b n‖ ^ 2 * rexp (-4 * π * n * Y / h)) := by ring

end w387988
