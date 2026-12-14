import P.M50856

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace w439130.w705092.v746865
open w772194 (v506607 w316825)

variable {n : ℕ}

private def w514338 (w183258 : v506607 n) (ρ : Fin n → ℝ) (w : v506607 n) : v506607 n := fun i => w183258 i + (ρ i : ℂ) * w i

private lemma w070963 (w183258 : v506607 n) (ρ : Fin n → ℝ) : Differentiable ℂ (w514338 w183258 ρ) := by
  unfold w514338
  exact differentiable_pi.2 fun i => (differentiable_const _).add
    ((differentiable_const _).mul (differentiable_apply i))

private def w836548 (w183258 : v506607 n) {ρ : Fin n → ℝ} (hρ : ∀ i, ρ i ≠ 0) : v506607 n ≃ᵐ v506607 n where
  toFun := w514338 w183258 ρ
  invFun z i := (z i - w183258 i) / ρ i
  left_inv w := by
    funext i
    have : (ρ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hρ i)
    simp only [w514338]
    field_simp
    ring
  right_inv z := by
    funext i
    have : (ρ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hρ i)
    simp only [w514338]
    field_simp
    ring
  measurable_toFun := (w070963 w183258 ρ).continuous.measurable
  measurable_invFun := by
    change Measurable fun (z : v506607 n) (i : Fin n) => (z i - w183258 i) / (ρ i : ℂ)
    exact Measurable.of_eval fun i => ((measurable_pi_apply i).sub_const _).div_const _

private lemma w482599 (a : ℂ) {r : ℝ} (hr : r ≠ 0) :
    (volume : Measure ℂ).map (fun z => a + (r : ℂ) * z) = ENNReal.ofReal (r ^ 2)⁻¹ • volume := by
  have h : (fun z : ℂ => a + (r : ℂ) * z) = (a + ·) ∘ (r • ·) := by
    funext z
    simp [Complex.real_smul]
  rw [h, ← Measure.map_map (measurable_const_add a) (measurable_const_smul r),
    Measure.map_addHaar_smul volume hr, Measure.map_smul, Measure.IsAddLeftInvariant.map_add_left_eq_self,
    Complex.finrank_real_complex, abs_of_nonneg (by positivity)]
  exact (measurable_const_add a).aemeasurable

private lemma w862902 (c : ℝ) : SigmaFinite (ENNReal.ofReal c • (volume : Measure ℂ)) := by
  rw [show ENNReal.ofReal c • (volume : Measure ℂ) = c.toNNReal • volume from (ENNReal.smul_def _ _).symm]
  infer_instance

private lemma w698543 (w183258 : v506607 n) {ρ : Fin n → ℝ} (hρ : ∀ i, ρ i ≠ 0) :
    (volume : Measure (v506607 n)).map (w514338 w183258 ρ) = (∏ i, ENNReal.ofReal (ρ i ^ 2)⁻¹) • volume := by
  have hσ : ∀ i, SigmaFinite ((volume : Measure ℂ).map (fun z => w183258 i + (ρ i : ℂ) * z)) := fun i => by
    rw [w482599 _ (hρ i)]
    exact w862902 _
  have key := Measure.pi_map_pi (μ := fun _ : Fin n => (volume : Measure ℂ))
    (f := fun i z => w183258 i + (ρ i : ℂ) * z) (fun i => by fun_prop)
  have hσ' : ∀ i, SigmaFinite (ENNReal.ofReal (ρ i ^ 2)⁻¹ • (volume : Measure ℂ)) := fun i =>
    w862902 _
  simp only [w482599 _ (hρ _)] at key
  change (Measure.pi fun _ : Fin n => (volume : Measure ℂ)).map (w514338 w183258 ρ) = _
  rw [show w514338 w183258 ρ = fun x i => w183258 i + (ρ i : ℂ) * x i from rfl, key]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, volume_pi, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
  rfl

private lemma w717282 (w183258 : v506607 n) {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    (f : v506607 n → ℝ≥0∞) :
    ∫⁻ z in v185148 w183258 ρ, f z = (∏ i, ENNReal.ofReal (ρ i ^ 2)) * ∫⁻ w in ball 0 1, f (w514338 w183258 ρ w) := by
  have w694965 : ∀ i, ρ i ≠ 0 := fun i => (hρ i).ne'
  set e := w836548 w183258 w694965
  have w728137 : (∏ i, ENNReal.ofReal (ρ i ^ 2)) * ∏ i, ENNReal.ofReal (ρ i ^ 2)⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (pow_pos (hρ i) 2).ne', ENNReal.ofReal_one]
  have hvol : (volume : Measure (v506607 n)) = (∏ i, ENNReal.ofReal (ρ i ^ 2)) • volume.map e := by
    rw [show (e : v506607 n → v506607 n) = w514338 w183258 ρ from rfl, w698543 w183258 w694965, smul_smul, w728137,
      one_smul]
  have hpre : e ⁻¹' v185148 w183258 ρ = ball 0 1 := by
    ext w
    simp only [mem_preimage, v185148, mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    change (∀ i, ‖w183258 i + (ρ i : ℂ) * w i - w183258 i‖ < ρ i) ↔ _
    refine forall_congr' fun i => ?_
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ i).le]
    exact mul_lt_iff_lt_one_right (hρ i)
  conv_lhs => rw [hvol]
  rw [Measure.restrict_smul, lintegral_smul_measure, e.restrict_map, lintegral_map_equiv, hpre]
  rfl

private lemma w128129 : 1 ≤ volume (ball (0 : v506607 n) 1) := by
  rw [ball_pi _ one_pos, volume_pi_pi]
  refine Finset.one_le_prod fun i _ => ?_
  rw [Complex.volume_ball]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  have : (1 : ℝ≥0) ≤ NNReal.pi := by
    rw [← NNReal.coe_le_coe, NNReal.coe_real_pi, NNReal.coe_one]
    linarith [Real.pi_gt_three]
  exact_mod_cast this

private lemma w865256 (Δ : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ζ : v506607 n => MvPolynomial.eval ζ Δ := by
  induction Δ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (differentiable_apply i)

theorem w720668 : w665337 := by
  intro w499379 w338512 connected n w183258 ρ Δ F hρ hΔ hF
  by_cases htop : ∫⁻ ζ in {ζ ∈ v185148 w183258 ρ | MvPolynomial.eval ζ Δ ≠ 0}, ‖F ζ‖ₑ ^ 2 = ⊤
  · rw [htop]
    exact le_top
  have w647932 : Δ ≠ 0 := by
    rintro rfl
    simp at hΔ
  have hopen : IsOpen (v185148 w183258 ρ) := by
    have : v185148 w183258 ρ = ⋂ i, (fun ζ : v506607 n => ‖ζ i - w183258 i‖) ⁻¹' Iio (ρ i) := by
      ext ζ
      simp [v185148]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_Iio.preimage (by fun_prop)
  have hcont : Continuous fun ζ : v506607 n => MvPolynomial.eval ζ Δ := (w865256 Δ).continuous
  have w292511 : IsOpen {ζ ∈ v185148 w183258 ρ | MvPolynomial.eval ζ Δ ≠ 0} :=
    hopen.inter (isOpen_ne_fun hcont continuous_const)
  obtain ⟨w005232, w532567, -⟩ := connected n (v185148 w183258 ρ) Δ hopen w647932
  obtain ⟨g, hg, w295084⟩ := w338512 n (v185148 w183258 ρ) (fun ζ => MvPolynomial.eval ζ Δ) F hopen
    (w865256 Δ).differentiableOn w005232 hF fun _ _ =>
      ⟨1, one_pos, lt_of_le_of_lt (lintegral_mono_set inter_subset_right) (lt_top_iff_ne_top.2 htop)⟩
  have w856923 : w183258 ∈ {ζ ∈ v185148 w183258 ρ | MvPolynomial.eval ζ Δ ≠ 0} := ⟨fun i => by simpa using hρ i, hΔ⟩
  have hint : ∫⁻ ζ in {ζ ∈ v185148 w183258 ρ | MvPolynomial.eval ζ Δ ≠ 0}, ‖F ζ‖ₑ ^ 2 =
      ∫⁻ ζ in v185148 w183258 ρ, ENNReal.ofReal (‖g ζ‖ ^ 2) := by
    rw [setLIntegral_congr_fun w292511.measurableSet fun ζ hζ => by rw [← w295084 hζ]]
    refine setLIntegral_congr (ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 (sep_subset _ _), measure_empty], measure_mono_null (fun ζ hζ => ?_) w532567⟩) |>.trans
      (lintegral_congr fun ζ => ?_)
    · by_contra h
      exact hζ.2 ⟨hζ.1, h⟩
    · rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hint, w717282 w183258 hρ]
  set G := fun w => g (w514338 w183258 ρ w)
  have hmaps : MapsTo (w514338 w183258 ρ) (ball 0 1) (v185148 w183258 ρ) := fun w hw i => by
    have hw' : ‖w i‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm w i) (mem_ball_zero_iff.1 hw)
    change ‖w183258 i + (ρ i : ℂ) * w i - w183258 i‖ < ρ i
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ i).le]
    exact mul_lt_of_lt_one_right (hρ i) hw'
  have hG : DifferentiableOn ℂ G (ball 0 1) :=
    hg.comp (w070963 w183258 ρ).differentiableOn hmaps
  have w850081 := ((w499379 n (ball 0 1) isOpen_ball).1 G hG).2 0 1 one_pos subset_rfl
  have w736210 : G 0 = F w183258 := by
    have : w514338 w183258 ρ 0 = w183258 := by
      funext i
      simp [w514338]
    simp only [G, this]
    exact w295084 w856923
  rw [w736210] at w850081
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity,
    mul_comm (∏ i, _)]
  gcongr
  calc ENNReal.ofReal (‖F w183258‖ ^ 2) = ENNReal.ofReal (‖F w183258‖ ^ 2) * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal (‖F w183258‖ ^ 2) * volume (ball (0 : v506607 n) 1) := by gcongr; exact w128129
    _ ≤ _ := w850081

end w439130.w705092.v746865
