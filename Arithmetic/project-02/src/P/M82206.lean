import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

namespace w666402

open w772194 (v506607 w142498 w292380 v809484 w737356)
open Filter Topology Metric
open scoped ContDiff

theorem w069511 {ι : Type} [Fintype ι] {r : ℕ∞ω} : ContDiff ℝ r (w142498 : (ι → ℂ) → ℝ) := by
  show ContDiff ℝ r (fun v : ι → ℂ => ∑ i, ‖v i‖ ^ 2)
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ ℂ i)

theorem w584610 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ w142498 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem w931118 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    w292380 (f + g) y v = w292380 f y v + w292380 g y v := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have w000881 : fderiv ℝ (f + g) =ᶠ[𝓝 y] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z w922698 hz2
    exact fderiv_add (w922698.differentiableAt (by norm_num)) (hz2.differentiableAt (by norm_num))
  have h2 : fderiv ℝ (fderiv ℝ (f + g)) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y := by
    rw [w000881.fderiv_eq]; exact fderiv_add hf1 hg1
  unfold w292380
  rw [h2]
  simp only [FunLike.coe_add, Pi.add_apply]
  ring

theorem w677152 (hL : w566298) {m j : ℕ} {H : v506607 m → v506607 j} {q : v506607 m}
    (hH : AnalyticAt ℂ H q)
    (v : v506607 m) : w292380 (w142498 ∘ H) q v = w142498 (fderiv ℂ H q v) := by
  rw [hL.2.1 (v506607 m) (v506607 j) w142498 H q v w069511.contDiffAt hH]
  exact (hL.2.2.2 j (H q) (fderiv ℂ H q v)).1

theorem w292426 {y : ℝ} (hy : y < 1) :
    deriv (fun x : ℝ => (1 - x)⁻¹) y = ((1 - y) ^ 2)⁻¹ := by
  have w713276 : (1 : ℝ) - y ≠ 0 := by linarith
  have h := ((hasDerivAt_id y).const_sub 1).inv w713276
  rw [show (fun x : ℝ => (1 - x)⁻¹) = (fun x => 1 - id x)⁻¹ from rfl, h.deriv]
  simp

theorem w927937 {y : ℝ} (hy : y < 1) :
    0 ≤ deriv (deriv fun x : ℝ => (1 - x)⁻¹) y := by
  have w000881 : deriv (fun x : ℝ => (1 - x)⁻¹) =ᶠ[𝓝 y] fun x => ((1 - x) ^ 2)⁻¹ := by
    filter_upwards [Iio_mem_nhds hy] with x hx using w292426 hx
  have w713276 : ((1 : ℝ) - y) ^ 2 ≠ 0 := pow_ne_zero _ (by linarith)
  have h := (((hasDerivAt_id y).const_sub 1).pow 2).inv w713276
  rw [w000881.deriv_eq, show (fun x : ℝ => ((1 - x) ^ 2)⁻¹) = ((fun x => 1 - id x) ^ 2)⁻¹ from rfl,
    h.deriv]
  have hpos : 0 < 1 - y := by linarith
  simp only [id]
  apply div_nonneg _ (by positivity)
  norm_num
  nlinarith [hpos]

theorem w882623 (hL : w566298) {m k : ℕ} {g : v506607 m → ℂ}
    {F : v506607 m → v506607 k}
    (hg : Continuous g) (hgA : ∀ q, g q ≠ 0 → AnalyticAt ℂ g q)
    (w786050 : ∀ q, g q ≠ 0 → AnalyticAt ℂ F q) :
    w737356 {q | g q ≠ 0 ∧ w142498 (F q) < 1} := by
  set Ω := {q | g q ≠ 0 ∧ w142498 (F q) < 1} with w976298
  set G : v506607 m → v506607 (m + 1) := fun q => Fin.cons (g q)⁻¹ q with hG
  set χ : ℝ → ℝ := fun x => (1 - x)⁻¹ with hχ
  have w091380 : ∀ q, g q ≠ 0 → AnalyticAt ℂ G q := by
    intro q hq
    refine analyticAt_pi_iff.mpr fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      exact (hgA q hq).inv hq
    · simp only [Fin.cons_succ]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).analyticAt q
  have w298630 : ∀ x : ℝ, x < 1 → ContDiffAt ℝ ∞ χ x := fun x hx =>
    (contDiffAt_const.sub contDiffAt_id).inv (by simp only [id]; linarith)
  have w396298 : ∀ q, g q ≠ 0 → ContDiffAt ℝ ∞ (w142498 ∘ G) q := fun q hq =>
    w069511.contDiffAt.comp q (((w091380 q hq).contDiffAt).restrict_scalars ℝ)
  have w484146 : ∀ q, g q ≠ 0 → ContDiffAt ℝ ∞ (w142498 ∘ F) q := fun q hq =>
    w069511.contDiffAt.comp q (((w786050 q hq).contDiffAt).restrict_scalars ℝ)
  have hρ : ∀ q ∈ Ω, ContDiffAt ℝ ∞ (w142498 ∘ G + χ ∘ (w142498 ∘ F)) q := fun q hq =>
    (w396298 q hq.1).add ((w298630 _ hq.2).comp q (w484146 q hq.1))
  have w504293 : ∀ x : ℝ, x < 1 → 0 < χ x := fun x hx => inv_pos.mpr (by linarith)
  have w786100 : ∀ q, w142498 (G q) = ‖(g q)⁻¹‖ ^ 2 + w142498 q := fun q => by
    simp only [hG, w142498, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hFc : ∀ q, g q ≠ 0 → ContinuousAt (fun z => w142498 (F z)) q := fun q hq =>
    (w069511 (r := 0)).continuous.continuousAt.comp (w786050 q hq).continuousAt
  have hopen : IsOpen Ω := by
    refine isOpen_iff_mem_nhds.mpr fun q hq => ?_
    have h1 : ∀ᶠ z in 𝓝 q, g z ≠ 0 := hg.continuousAt.eventually_ne hq.1
    have h2 : ∀ᶠ z in 𝓝 q, w142498 (F z) < 1 := (hFc q hq.1).eventually_lt continuousAt_const hq.2
    filter_upwards [h1, h2] with z w922698 hz2
    exact ⟨w922698, hz2⟩
  refine ⟨hopen, w142498 ∘ G + χ ∘ (w142498 ∘ F), fun q hq => (hρ q hq).contDiffWithinAt, ?_, ?_⟩
  · intro q hq v
    have w013713 : (2 : ℕ∞ω) ≤ ∞ := by
      simp
    have w009678 : ContDiffAt ℝ 2 (χ ∘ (w142498 ∘ F)) q :=
      ((w298630 _ hq.2).comp q (w484146 q hq.1)).of_le w013713
    rw [w931118 ((w396298 q hq.1).of_le w013713) w009678,
      w677152 hL (w091380 q hq.1),
      hL.2.2.1 (v506607 m) χ (w142498 ∘ F) q v ((w484146 q hq.1).of_le w013713)
        ((w298630 _ hq.2).of_le w013713),
      w677152 hL (w786050 q hq.1)]
    have w110546 : 0 ≤ deriv χ ((w142498 ∘ F) q) := by
      rw [Function.comp_apply, hχ, w292426 hq.2]; positivity
    have w469865 := w927937 hq.2
    have := w584610 (fderiv ℂ G q v)
    have := w584610 (fderiv ℂ F q v)
    have : 0 ≤ deriv χ ((w142498 ∘ F) q) * w142498 (fderiv ℂ F q v) := mul_nonneg w110546 (w584610 _)
    have w973044 : 0 ≤ deriv (deriv χ) ((w142498 ∘ F) q) := by
      rw [Function.comp_apply, hχ]; exact w469865
    exact add_nonneg (w584610 _)
      (add_nonneg (mul_nonneg w110546 (w584610 _)) (mul_nonneg w973044 (sq_nonneg _)))
  · intro c
    have w619423 : ∀ y ∈ Ω, (w142498 ∘ G + χ ∘ (w142498 ∘ F)) y ≤ c →
        w142498 y ≤ c ∧ 1 ≤ c * ‖g y‖ ^ 2 ∧ c * w142498 (F y) ≤ c - 1 := by
      intro y hy w046161
      simp only [Pi.add_apply, Function.comp_apply, w786100] at w046161
      have hx0 := w584610 (F y)
      have h1x : 0 < 1 - w142498 (F y) := by linarith [hy.2]
      have w221749 : χ (w142498 (F y)) * (1 - w142498 (F y)) = 1 := by
        simp only [hχ]; exact inv_mul_cancel₀ h1x.ne'
      have w549795 := w504293 _ hy.2
      have w453817 : 0 < ‖g y‖ ^ 2 := by have := norm_pos_iff.mpr hy.1; positivity
      have w549444 : ‖(g y)⁻¹‖ ^ 2 * ‖g y‖ ^ 2 = 1 := by
        rw [norm_inv, inv_pow]; exact inv_mul_cancel₀ w453817.ne'
      have w934268 : 0 ≤ ‖(g y)⁻¹‖ ^ 2 := by positivity
      have hy0 := w584610 y
      refine ⟨by linarith, ?_, ?_⟩
      · nlinarith
      · nlinarith
    by_cases hc : c < 1
    · convert isCompact_empty
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro hy
      by_contra hle
      push Not at hle
      obtain ⟨h1, h2, h3⟩ := w619423 y hy hle
      nlinarith [w584610 (F y), w584610 y, sq_nonneg ‖g y‖]
    push Not at hc
    set K0 := {q : v506607 m | w142498 q ≤ c ∧ 1 ≤ c * ‖g q‖ ^ 2} with w950928
    have hK0 : IsClosed K0 :=
      (isClosed_le (w069511 (r := 0)).continuous continuous_const).inter
        (isClosed_le continuous_const (continuous_const.mul (hg.norm.pow 2)))
    have w262577 : ∀ q ∈ K0, g q ≠ 0 := fun q hq h => by
      have := hq.2
      rw [h, norm_zero] at this
      norm_num at this
    set K := K0 ∩ (fun z => w142498 (F z)) ⁻¹' {x | c * x ≤ c - 1} with w423438
    have hK : IsClosed K := ContinuousOn.preimage_isClosed_of_isClosed
      (fun q hq => (hFc q (w262577 q hq)).continuousWithinAt) hK0
      (isClosed_le (continuous_const.mul continuous_id) continuous_const)
    have w099806 : K ⊆ Ω := fun q hq => ⟨w262577 q hq.1, by
      have h := hq.2
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at h
      nlinarith⟩
    have hS : {y ∈ Ω | (w142498 ∘ G + χ ∘ (w142498 ∘ F)) y ≤ c} =
        K ∩ (w142498 ∘ G + χ ∘ (w142498 ∘ F)) ⁻¹' Set.Iic c := by
      ext y
      constructor
      · rintro ⟨hy, w046161⟩
        obtain ⟨h1, h2, h3⟩ := w619423 y hy w046161
        exact ⟨⟨⟨h1, h2⟩, h3⟩, w046161⟩
      · rintro ⟨hy, w046161⟩
        exact ⟨w099806 hy, w046161⟩
    rw [hS]
    have w005232 : IsClosed (K ∩ (w142498 ∘ G + χ ∘ (w142498 ∘ F)) ⁻¹' Set.Iic c) :=
      ContinuousOn.preimage_isClosed_of_isClosed
        (fun q hq => (hρ q (w099806 hq)).continuousAt.continuousWithinAt) hK isClosed_Iic
    refine (isCompact_closedBall (0 : v506607 m) (c + 1)).of_isClosed_subset w005232 fun y hy => ?_
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => ?_
    have hyc := hy.1.1.1
    have hi : ‖y i‖ ^ 2 ≤ w142498 y :=
      Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg ‖y j‖)
        (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖y i‖ - 1), norm_nonneg (y i)]


theorem w124187 {ι : Type} [Fintype ι] (c : ℂ) (v : ι → ℂ) : w142498 (c • v) = ‖c‖ ^ 2 * w142498 v := by
  simp only [w142498, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem w568752 {m : ℕ} (a : ℂ) (q : v506607 m) :
    w142498 (Fin.cons a q : v506607 (m + 1)) = ‖a‖ ^ 2 + w142498 q := by
  simp only [w142498, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

def B {m : ℕ} (g : v506607 m → ℂ) (k : ℕ) : Set (v506607 m) :=
  {q | g q ≠ 0 ∧ w142498 q + ‖(g q)⁻¹‖ ^ 2 < k + 1}

theorem w687426 (hL : w772194.w566298) {m : ℕ} {g : v506607 m → ℂ} (hg : Continuous g)
    (hgA : ∀ q, g q ≠ 0 → AnalyticAt ℂ g q) (k : ℕ) : w737356 (B g k) := by
  set c : ℂ := Complex.ofReal (Real.sqrt ((k : ℝ) + 1))⁻¹ with hc
  set F : v506607 m → v506607 (m + 1) := fun q => c • (Fin.cons (g q)⁻¹ q : v506607 (m + 1)) with hF
  have w786050 : ∀ q, g q ≠ 0 → AnalyticAt ℂ F q := by
    intro q hq
    have hG : AnalyticAt ℂ (fun q => (Fin.cons (g q)⁻¹ q : v506607 (m + 1))) q := by
      refine analyticAt_pi_iff.mpr fun i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
        exact (hgA q hq).inv hq
      · simp only [Fin.cons_succ]
        exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).analyticAt q
    exact hG.const_smul (c := c)
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have w009678 : ‖c‖ ^ 2 = ((k : ℝ) + 1)⁻¹ := by
    rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hk.le]
  have w181343 : B g k = {q | g q ≠ 0 ∧ w142498 (F q) < 1} := by
    ext q
    simp only [B, Set.mem_ofPred_eq, hF, w124187, w568752, w009678]
    refine and_congr_right fun _ => ?_
    rw [inv_mul_lt_iff₀ hk, mul_one, add_comm (w142498 q)]
  rw [w181343]
  exact w882623 hL hg hgA w786050

theorem w154446 {m : ℕ} {g : v506607 m → ℂ} (hg : Continuous g) (k : ℕ) :
    IsCompact (closure (B g k)) ∧ closure (B g k) ⊆ {q | g q ≠ 0} := by
  set c : ℝ := (k : ℝ) + 1 with hc
  have hk : (0 : ℝ) < c := by positivity
  set K := {q : v506607 m | w142498 q ≤ c ∧ 1 ≤ c * ‖g q‖ ^ 2} with w423438
  have hK : IsClosed K :=
    (isClosed_le (w069511 (r := 0)).continuous continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul (hg.norm.pow 2)))
  have hBK : B g k ⊆ K := by
    intro q hq
    obtain ⟨h1, h2⟩ := hq
    have w453817 : 0 < ‖g q‖ ^ 2 := by have := norm_pos_iff.mpr h1; positivity
    have w549444 : ‖(g q)⁻¹‖ ^ 2 * ‖g q‖ ^ 2 = 1 := by
      rw [norm_inv, inv_pow]; exact inv_mul_cancel₀ w453817.ne'
    have w934268 : 0 ≤ ‖(g q)⁻¹‖ ^ 2 := by positivity
    have w190203 := w584610 q
    refine ⟨by linarith, ?_⟩
    nlinarith
  have w005232 : closure (B g k) ⊆ K := closure_minimal hBK hK
  refine ⟨(isCompact_closedBall (0 : v506607 m) (c + 1)).of_isClosed_subset isClosed_closure
    (w005232.trans fun y hy => ?_), w005232.trans fun q hq h => ?_⟩
  · rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => ?_
    have hyc := hy.1
    have hi : ‖y i‖ ^ 2 ≤ w142498 y :=
      Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg ‖y j‖)
        (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖y i‖ - 1), norm_nonneg (y i)]
  · have := hq.2
    rw [h, norm_zero] at this
    norm_num at this

end w666402

theorem w666402 : w959533 := by
  intro w537204 n Δ
  have hg : Continuous fun ξ : w772194.v506607 n => MvPolynomial.eval ξ Δ :=
    MvPolynomial.continuous_eval Δ
  have hgA : ∀ q : w772194.v506607 n, MvPolynomial.eval q Δ ≠ 0 →
      AnalyticAt ℂ (fun ξ : w772194.v506607 n => MvPolynomial.eval ξ Δ) q :=
    fun q _ => AnalyticOnNhd.eval_mvPolynomial Δ q (Set.mem_univ q)
  refine ⟨w666402.B (fun ξ => MvPolynomial.eval ξ Δ), ?_, ?_, fun k =>
    ⟨w666402.w687426 w537204.w292380 hg hgA k, w666402.w154446 hg k⟩⟩
  · intro a b hab q hq
    refine ⟨hq.1, lt_of_lt_of_le hq.2 ?_⟩
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  · ext ξ
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩
      exact hk.1
    · intro h
      obtain ⟨k, hk⟩ := exists_nat_gt (w772194.w142498 ξ + ‖(MvPolynomial.eval ξ Δ)⁻¹‖ ^ 2)
      exact ⟨k, h, by linarith [w666402.w584610 ξ]⟩

end w439130.w705092.v651840
