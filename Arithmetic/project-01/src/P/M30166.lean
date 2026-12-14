import P.M61363
import P.M89577
import P.M65134
import P.M47531
import P.M19624
import P.M19806
import P.M46212
import P.M51161

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194.w214748

open w782822 w243892

variable {N R : ℕ}


private theorem w257996 {y : v506607 N} (hy : y ≠ 0) : w142498 y ≠ 0 := by
  intro h
  apply hy
  funext i
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h i (Finset.mem_univ i)
  simpa using h'

private theorem w124187 (a : ℂ) (y : v506607 N) : w142498 (a • y) = ‖a‖ ^ 2 * w142498 y := by
  simp only [w142498, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem w970712 (y : v506607 N) : ‖y‖ ^ 2 ≤ w142498 y := by
  have h0 : 0 ≤ w142498 y := Finset.sum_nonneg fun _ _ => by positivity
  have : ‖y‖ ≤ Real.sqrt (w142498 y) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  calc ‖y‖ ^ 2 ≤ Real.sqrt (w142498 y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = w142498 y := Real.sq_sqrt h0

private theorem w536671 {a : ℂ} (ha : a ≠ 0) (y : v506607 N) (l : Fin N) : w892567 (a • y) l = w892567 y l := by
  funext k
  simp only [w892567, Pi.smul_apply, smul_eq_mul, w124187, star_mul', Complex.ofReal_mul, Complex.ofReal_pow]
  rcases eq_or_ne (w142498 y) 0 with h | h
  · simp [h]
  · have hn : ((‖a‖ : ℝ) : ℂ) ^ 2 = a * star a := by
      rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, mul_comm]; rfl
    rw [hn]
    have ha' : star a ≠ 0 := star_ne_zero.2 ha
    field_simp

theorem w487326 {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} (hσ : ∀ i l, (σ i l).IsHomogeneous e)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {a : ℂ} (ha : a ≠ 0) (y : v506607 N) :
    v668546 σ c (a • y) = ‖a‖ ^ (2 * e) / ‖a‖ ^ 2 * v668546 σ c y := by
  unfold v668546
  have w573381 : ∀ l, (fun i => w892567 (a • y) l ⬝ᵥ fun k => MvPolynomial.eval (a • y) (σ i k)) =
      (a ^ e) • fun i => w892567 y l ⬝ᵥ fun k => MvPolynomial.eval y (σ i k) := by
    intro l
    funext i
    rw [w536671 ha]
    have : (fun k => MvPolynomial.eval (a • y) (σ i k)) = (a ^ e) • fun k => MvPolynomial.eval y (σ i k) := by
      funext k
      rw [w503190.v565175 (hσ i k)]
      rfl
    rw [this, dotProduct_smul]
    rfl
  simp only [w573381, w584738.w522873, w767960.w595330 c ha, ← Finset.mul_sum, w124187, norm_pow]
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  rw [← pow_mul, mul_comm e 2]
  rcases eq_or_ne (w142498 y) 0 with h | h
  · simp [h]
  · field_simp

private theorem w485185 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : v506607 N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (v668546 σ c) y := by
  have w654061 : ContDiffAt ℝ 2 (w142498 : v506607 N → ℝ) y := w083590.w069511.contDiffAt
  have w232778 : ContDiffAt ℝ 2 (fun x : v506607 N => ((w142498 x : ℝ) : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y w654061
  have w628178 : ContDiffAt ℝ 2 (fun x : v506607 N => (((w142498 x)⁻¹ : ℝ) : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y (w654061.inv (w257996 hy))
  have w721131 : ∀ k, ContDiffAt ℝ 2 (fun x : v506607 N => x k) y := fun k => (contDiff_apply ℝ ℂ k).contDiffAt
  have hconj : ∀ k, ContDiffAt ℝ 2 (fun x : v506607 N => star (x k)) y := fun k =>
    Complex.conjCLE.contDiff.contDiffAt.comp y (w721131 k)
  have w908846 : ∀ l k, ContDiffAt ℝ 2 (fun x : v506607 N => w892567 x l k) y := by
    intro l k
    have : (fun x : v506607 N => w892567 x l k) =
        fun x => (if l = k then 1 else 0) - x l * star (x k) * (((w142498 x)⁻¹ : ℝ) : ℂ) := by
      funext x
      simp [w892567, div_eq_mul_inv]
    rw [this]
    exact contDiffAt_const.sub (((w721131 l).mul (hconj k)).mul w628178)
  have heval : ∀ p : MvPolynomial (Fin N) ℂ, ContDiffAt ℝ 2 (fun x : v506607 N => MvPolynomial.eval x p) y :=
    fun p => ((w503190.w274650 p y).contDiffAt).restrict_scalars ℝ
  have w632393 : ContDiffAt ℝ 2 (fun x : v506607 N => fun i j => w177019 c x i j) y :=
    ((w767960.w177090 c).contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
  have hsum : ContDiffAt ℝ 2 (fun x : v506607 N =>
      ∑ l, w098123 (w177019 c x) fun i => w892567 x l ⬝ᵥ fun k => MvPolynomial.eval x (σ i k)) y := by
    refine ContDiffAt.sum fun l _ => ?_
    refine w083590.w916361 (G := fun x i j => w177019 c x i j) w632393 ?_
    refine contDiffAt_pi.2 fun i => ?_
    exact ContDiffAt.sum fun k _ => (w908846 l k).mul (heval _)
  exact hsum.div w654061 (w257996 hy)

private def w923716 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) (q : ℂ × v506607 N) : ℝ :=
  ‖q.1‖ ^ 2 * (w142498 q.2 ^ β * v668546 σ c q.2)

private theorem w948599 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (β : ℕ) {q : ℂ × v506607 N} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ 2 (w923716 σ c β) q := by
  have h1 : ContDiffAt ℝ 2 (fun q : ℂ × v506607 N => ‖q.1‖ ^ 2) q :=
    (contDiff_norm_sq ℝ).contDiffAt.comp q contDiffAt_fst
  have h2 : ContDiffAt ℝ 2 (fun q : ℂ × v506607 N => w142498 q.2 ^ β) q :=
    (w083590.w069511.contDiffAt.comp q contDiffAt_snd).pow β
  have h3 : ContDiffAt ℝ 2 (fun q : ℂ × v506607 N => v668546 σ c q.2) q :=
    (w485185 σ c hq).comp q contDiffAt_snd
  exact h1.mul (h2.mul h3)

private theorem w091472 {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ i l, (σ i l).IsHomogeneous e) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (b : ℕ)
    {a : ℂ} (ha : a ≠ 0) (w : ℂ) (y : v506607 N) :
    w923716 σ c (b + 1) (w, a • y) = (‖a‖ ^ 2) ^ (b + e) * w923716 σ c (b + 1) (w, y) := by
  simp only [w923716, w487326 hσ c ha, w124187]
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  field_simp
  ring

private theorem w713286 :
    IsCompact (closedBall (0 : ℂ) 1 ×ˢ {y : v506607 N | w142498 y = 1}) := by
  refine (isCompact_closedBall 0 1).prod (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
  · exact isClosed_eq (w083590.w069511 (n := 0)).continuous continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : v506607 N)) (r := 1)).subset fun y hy => ?_
    rw [mem_closedBall, dist_zero_right]
    have h := w970712 y
    rw [show w142498 y = 1 from hy] at h
    nlinarith [norm_nonneg y]

private theorem w786507 (hL : w566298) {e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ i l, (σ i l).IsHomogeneous e) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (b : ℕ) :
    ∃ K ≥ 0, ∀ (X : ℂ → v506607 N) (z : ℂ), AnalyticAt ℂ X z → X z ≠ 0 → w142498 (X z) ≤ 1 → ‖z‖ ≤ 1 →
      w292380 (fun t => ‖t‖ ^ 2 * (w142498 (X t) ^ (b + 1) * v668546 σ c (X t))) z 1 ≤
        K * (1 + w142498 (deriv X z) / w142498 (X z)) := by
  obtain ⟨K, hK0, hK⟩ := w967906.w217777 (f := w923716 σ c (b + 1)) w713286
    fun q hq => w948599 σ c (b + 1) fun h0 => by
      have h1 : w142498 q.2 = 1 := hq.2
      rw [h0] at h1
      simp [w142498] at h1
  refine ⟨K, hK0, fun X z hX w861617 hX1 hz => ?_⟩
  set ν := w142498 (X z) with hν
  have w221587 : 0 < ν := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => by positivity) (w257996 w861617).symm
  have hq : 0 ≤ w142498 (deriv X z) / ν := div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) w221587.le
  set a : ℂ := (((Real.sqrt ν)⁻¹ : ℝ) : ℂ) with ha
  have hnorm : ‖a‖ ^ 2 * ν = 1 := by
    rw [ha, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt w221587.le, inv_mul_cancel₀ w221587.ne']
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    simp at hnorm
  set Y : ℂ → ℂ × v506607 N := fun t => (t, a • X t) with hY
  have w990265 : (fun t => ‖t‖ ^ 2 * (w142498 (X t) ^ (b + 1) * v668546 σ c (X t))) =
      (fun x => ν ^ (b + e) * x) ∘ (w923716 σ c (b + 1) ∘ Y) := by
    funext t
    simp only [Function.comp, hY, w091472 hσ c b ha0]
    rw [show ν ^ (b + e) * ((‖a‖ ^ 2) ^ (b + e) * w923716 σ c (b + 1) (t, X t)) =
        w923716 σ c (b + 1) (t, X t) by rw [← mul_assoc, ← mul_pow, mul_comm ν, hnorm, one_pow, one_mul]]
    simp only [w923716]
  have w206874 : AnalyticAt ℂ Y z := analyticAt_id.prod ((analyticAt_const (v := a)).smul hX)
  have w482913 : (Y z).2 ≠ 0 := smul_ne_zero ha0 w861617
  have w917051 : ContDiffAt ℝ 2 (w923716 σ c (b + 1)) (Y z) := w948599 σ c (b + 1) w482913
  have hcomp : ContDiffAt ℝ 2 (w923716 σ c (b + 1) ∘ Y) z :=
    w917051.comp z (w206874.contDiffAt.restrict_scalars ℝ)
  have hχ : ContDiffAt ℝ 2 (fun x : ℝ => ν ^ (b + e) * x) ((w923716 σ c (b + 1) ∘ Y) z) :=
    contDiffAt_const.mul contDiffAt_id
  rw [w990265, hL.2.2.1 ℂ _ _ z 1 hcomp hχ, hL.2.1 ℂ (ℂ × v506607 N) _ Y z 1 w917051 w206874]
  have hd : deriv (fun x : ℝ => ν ^ (b + e) * x) = fun _ => ν ^ (b + e) := by
    funext x
    simp
  have hderiv : fderiv ℂ Y z 1 = (1, a • deriv X z) := by
    have h : HasDerivAt Y (1, a • deriv X z) z :=
      (hasDerivAt_id z).prodMk (hX.differentiableAt.hasDerivAt.const_smul a)
    rw [h.hasFDerivAt.fderiv]
    simp
  rw [hd, hderiv]
  simp only [deriv_const', zero_mul, add_zero]
  have hmem : Y z ∈ closedBall (0 : ℂ) 1 ×ˢ {y : v506607 N | w142498 y = 1} := by
    refine ⟨by simpa using hz, ?_⟩
    show w142498 (a • X z) = 1
    rw [w124187, hnorm]
  have w378092 := (abs_le.1 (hK (Y z) hmem (1, a • deriv X z))).2
  have w573381 : ‖((1 : ℂ), a • deriv X z)‖ ^ 2 ≤ 1 + w142498 (deriv X z) / ν := by
    rw [Prod.norm_def]
    have h1 : ‖a • deriv X z‖ ^ 2 ≤ w142498 (deriv X z) / ν := by
      refine (w970712 _).trans ?_
      have h2 : ‖a‖ ^ 2 * w142498 (deriv X z) * ν = w142498 (deriv X z) := by rw [mul_right_comm, hnorm, one_mul]
      rw [w124187, le_div_iff₀ w221587, h2]
    rcases le_total ‖(1 : ℂ)‖ ‖a • deriv X z‖ with h | h
    · rw [max_eq_right h]
      linarith [hq]
    · rw [max_eq_left h]
      simp only [norm_one, one_pow]
      linarith [hq]
  have w462571 : ν ^ (b + e) ≤ 1 := pow_le_one₀ w221587.le hX1
  have w827248 : 0 ≤ ν ^ (b + e) := by positivity
  have hR : 0 ≤ K * (1 + w142498 (deriv X z) / ν) :=
    mul_nonneg hK0 (by linarith [hq])
  calc ν ^ (b + e) * w292380 (w923716 σ c (b + 1)) (Y z) (1, a • deriv X z)
      ≤ ν ^ (b + e) * (K * (1 + w142498 (deriv X z) / ν)) :=
        mul_le_mul_of_nonneg_left (w378092.trans (mul_le_mul_of_nonneg_left w573381 hK0)) w827248
    _ ≤ K * (1 + w142498 (deriv X z) / ν) := by nlinarith

private theorem w312976 {u : ℂ → ℝ} (hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 u z) :
    IntegrableOn (fun z => w292380 u z 1) (ball (0 : ℂ) 1) := by
  refine (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1) ?_).mono_set ball_subset_closedBall
  intro z hz
  have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ u)) z :=
    (((hu z hz).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have : ContinuousAt (fun x => w292380 u x 1) z := by
    unfold w292380
    exact (((h2.clm_apply continuousAt_const).clm_apply continuousAt_const).add
      ((h2.clm_apply continuousAt_const).clm_apply continuousAt_const)).div_const 4
  exact this.continuousWithinAt

theorem w473458 (hL : w566298) {e : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (hσ : ∀ i l, (σ i l).IsHomogeneous e) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {β : ℕ}
    (hβ : 1 ≤ β) : ∃ A, ∀ X : ℂ → v506607 N, AnalyticOnNhd ℂ X (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 ∧ w142498 (X z) ≤ 1) →
        ∫ z in ball (0 : ℂ) 1, w292380 (fun t => ‖t‖ ^ 2 * (w142498 (X t) ^ β * v668546 σ c (X t))) z 1 ≤
          A * (1 + w075430 X) := by
  obtain ⟨b, rfl⟩ : ∃ b, β = b + 1 := ⟨β - 1, by omega⟩
  obtain ⟨K, hK0, hK⟩ := w786507 hL hσ c b
  refine ⟨K * ((volume (ball (0 : ℂ) 1)).toReal + 1), fun X hX w966046 => ?_⟩
  have w035842 : Continuous (w142498 : v506607 N → ℝ) := (w083590.w069511 (n := 0)).continuous
  have hfc : ContinuousOn (fun z => w142498 (deriv X z) / w142498 (X z)) (closedBall 0 1) := by
    intro z hz
    have h1 : ContinuousAt (fun z => w142498 (deriv X z)) z := w035842.continuousAt.comp (hX z hz).deriv.continuousAt
    have h2 : ContinuousAt (fun z => w142498 (X z)) z := w035842.continuousAt.comp (hX z hz).continuousAt
    exact (h1.div h2 (w257996 (w966046 z hz).1)).continuousWithinAt
  have hfi : IntegrableOn (fun z => w142498 (deriv X z) / w142498 (X z)) (ball 0 1) :=
    (hfc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hG : ∀ z ∈ closedBall (0 : ℂ) 1,
      ContDiffAt ℝ 2 (fun t => ‖t‖ ^ 2 * (w142498 (X t) ^ (b + 1) * v668546 σ c (X t))) z := fun z hz =>
    (w948599 σ c (b + 1) (w966046 z hz).1).comp z
      ((analyticAt_id.prod (hX z hz)).contDiffAt.restrict_scalars ℝ)
  have w645714 : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (ball 0 1) := integrableOn_const measure_ball_lt_top.ne
  have hE : 0 ≤ w075430 X := setIntegral_nonneg measurableSet_ball fun _ _ =>
    div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hV : 0 ≤ (volume (ball (0 : ℂ) 1)).toReal := ENNReal.toReal_nonneg
  calc ∫ z in ball (0 : ℂ) 1, w292380 (fun t => ‖t‖ ^ 2 * (w142498 (X t) ^ (b + 1) * v668546 σ c (X t))) z 1
      ≤ ∫ z in ball (0 : ℂ) 1, K * (1 + w142498 (deriv X z) / w142498 (X z)) := by
        refine setIntegral_mono_on (w312976 hG) ((w645714.add hfi).const_mul K) measurableSet_ball
          fun z hz => hK X z (hX z (ball_subset_closedBall hz)) (w966046 z (ball_subset_closedBall hz)).1
            (w966046 z (ball_subset_closedBall hz)).2 ?_
        simpa using (mem_ball_zero_iff.1 hz).le
    _ = K * ((volume (ball (0 : ℂ) 1)).toReal + w075430 X) := by
        rw [integral_const_mul, integral_add w645714 hfi]
        simp [w075430, Measure.real]
    _ ≤ K * ((volume (ball (0 : ℂ) 1)).toReal + 1) * (1 + w075430 X) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hK0
        nlinarith

end w439130.w772194.w214748
