import P.M98322
import P.M39666
import P.M49634

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194.v795747.w570096

open w439130.w772194 w439130.w772194.w055871

variable {N n : ℕ}

private lemma w310208 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (a : ℂ)
    (y : v506607 N) : MvPolynomial.eval (a • y) p = a ^ d * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hsum : ∑ i ∈ m.support, m i = d := (hp.degree_eq_sum_deg_support hm).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  ring

private lemma w124187 (a : ℂ) (y : v506607 N) : w142498 (a • y) = ‖a‖ ^ 2 * w142498 y := by
  simp only [w142498, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma w025137 {k : ℕ} (l : Fin k → ℂ) (B : Fin k → v506607 N) :
    v376252 (fun i => l i • B i) = (∏ i, ‖l i‖ ^ 2) * v376252 B := by
  have hM : (Matrix.of fun a b => star (l a • B a) ⬝ᵥ (l b • B b)) =
      Matrix.diagonal (fun a => star (l a)) * (Matrix.of fun a b => star (B a) ⬝ᵥ B b) * Matrix.diagonal l := by
    ext a b
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, star_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  unfold v376252
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have h : (∏ a, star (l a)) * (Matrix.of fun a b => star (B a) ⬝ᵥ B b).det * ∏ a, l a =
      ((∏ i, ‖l i‖ ^ 2 : ℝ) : ℂ) * (Matrix.of fun a b => star (B a) ⬝ᵥ B b).det := by
    rw [mul_comm _ (∏ a, l a), ← mul_assoc, ← Finset.prod_mul_distrib]
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.star_def]
    exact Complex.mul_conj' _
  rw [h, Complex.re_ofReal_mul]

theorem w862229 {C : Pair N n} {T T' : ℝ} {X : ℂ → v506607 N} {c : ℂ → Fin n → v506607 C.R}
    {L : ℂ → Fin (n + 1) → v506607 C.P} (h : C.w362971 T X c L) (hT : T ≤ T') : C.w362971 T' X c L :=
  ⟨h.1, w225626 h.2.1 hT, w225626 h.2.2.1 hT, w225626 h.2.2.2 hT⟩

theorem w435925 {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {T : ℝ} {b : ℂ → ι → E} (hb : w646351 T b) (i : ι) :
    w646351 T (fun z => b z i) := by
  have w521748 : AnalyticOnNhd ℂ (fun z => b z i) (closedBall 0 1) := fun z hz => analyticAt_pi_iff.1 (hb.1 z hz) i
  refine ⟨w521748, fun z hz => (norm_le_pi_norm (b z) i).trans (hb.2.1 z hz), ?_⟩
  have w167635 : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv (fun z => b z i) w‖ ^ 2 ≤ ‖deriv b w‖ ^ 2 := fun w hw => by
    have hw' := ball_subset_closedBall hw
    have w197245 : deriv (fun z => b z i) w = deriv b w i :=
      (congrFun (deriv_pi fun i => (analyticAt_pi_iff.1 (hb.1 w hw') i).differentiableAt) i).symm
    rw [w197245]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2
  have hi1 : IntegrableOn (fun w => ‖deriv (fun z => b z i) w‖ ^ 2) (ball (0 : ℂ) 1) :=
    ((w521748.deriv.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  have w264240 : IntegrableOn (fun w => ‖deriv b w‖ ^ 2) (ball (0 : ℂ) 1) :=
    ((hb.1.deriv.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  exact (setIntegral_mono_on hi1 w264240 measurableSet_ball w167635).trans hb.2.2

theorem w934557 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) {s : Set ℂ}
    {X : ℂ → v506607 N} {w : ℂ → v506607 R} (hX : AnalyticOnNhd ℂ X s) (hw : AnalyticOnNhd ℂ w s) :
    AnalyticOnNhd ℂ (fun z => v279246 σ (X z) (w z)) s := by
  intro z hz
  refine analyticAt_pi_iff.2 fun l => ?_
  simp only [v279246]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have hp := AnalyticAt.aeval_mvPolynomial (𝕜 := ℂ) (A := ℂ) (B := ℂ) (f := X) (z := z)
    (fun j => analyticAt_pi_iff.1 (hX z hz) j) (σ i l)
  exact (analyticAt_pi_iff.1 (hw z hz) i).mul (by simpa only [MvPolynomial.aeval_eq_eval] using hp)

theorem w647908 {w : ℂ → v506607 N} (hw : DifferentiableAt ℂ w 0) :
    deriv (fun z => z • w z) 0 = w 0 := by
  have h : HasDerivAt (fun z => z • w z) ((0 : ℂ) • deriv w 0 + (1 : ℂ) • w 0) 0 :=
    (hasDerivAt_id' 0).smul hw.hasDerivAt
  rw [h.deriv, zero_smul, one_smul, zero_add]

theorem w606982 {C : Pair N n} {x : v506607 N} {v : ℝ} (h : C.w538283 x v) {a : ℂ} (ha : a ≠ 0) :
    C.w538283 (a • x) v := by
  intro c
  obtain ⟨hf, w573381, w152904⟩ := C.degrees
  set d : Fin n → v506607 C.R := fun j => a ^ C.e • c j with hd
  have w745081 : ∀ {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : v506607 N) (w : v506607 R) (t : ℂ),
      v279246 σ y (t • w) = t • v279246 σ y w := by
    intro R P σ y w t
    funext l
    simp only [v279246, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have w291879 : ∀ w : v506607 C.R, v279246 C.field (a • x) w = a ^ C.e • v279246 C.field x w := by
    intro w
    funext l
    simp only [v279246, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w310208 (hf i l)]
    ring
  have w107972 : ∀ w : v506607 C.R, v279246 C.value (a • x) w = a ^ (C.e + C.k) • v279246 C.value x w := by
    intro w
    funext l
    simp only [v279246, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w310208 (w573381 i l)]
    ring
  have hV : C.v157218 (a • x) c =
      fun i => (Fin.cons (a ^ (C.k + 1)) (fun _ => a ^ C.k) : Fin (n + 1) → ℂ) i • C.v157218 x d i := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · funext l
      simp only [Pair.v157218, Fin.cons_zero, Pi.smul_apply, smul_eq_mul]
      exact w310208 (w152904 l) a x
    · simp only [Pair.v157218, Fin.cons_succ, w107972, hd, w745081, smul_smul, pow_add]
      ring_nf
  have hF : (Fin.cons (a • x) (fun j => v279246 C.field (a • x) (c j)) : Fin (n + 1) → v506607 N) =
      fun i => (Fin.cons a (fun _ => 1) : Fin (n + 1) → ℂ) i •
        (Fin.cons x (fun j => v279246 C.field x (d j)) : Fin (n + 1) → v506607 N) i := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [w291879, hd, w745081]
  rw [hV, w025137, hF, w025137, w124187]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, norm_one, one_pow, Finset.prod_const_one,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_pow, mul_one]
  have h1 := h d
  have hP : 0 ≤ (‖a‖ ^ (C.k + 1)) ^ 2 * ((‖a‖ ^ C.k) ^ 2) ^ n := by positivity
  calc (‖a‖ ^ (C.k + 1)) ^ 2 * ((‖a‖ ^ C.k) ^ 2) ^ n * v376252 (C.v157218 x d)
      ≤ (‖a‖ ^ (C.k + 1)) ^ 2 * ((‖a‖ ^ C.k) ^ 2) ^ n * (Real.exp v * w142498 x ^ ((n + 1) * C.k) *
          v376252 (Fin.cons x fun j => v279246 C.field x (d j) : Fin (n + 1) → v506607 N)) :=
        mul_le_mul_of_nonneg_left h1 hP
    _ = _ := by ring

private lemma w086785 : Continuous (w142498 : v506607 N → ℝ) := by
  unfold w142498
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2

private lemma w584023 {y : v506607 N} (hy : y ≠ 0) : 0 < w142498 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg ‖y j‖) (Finset.mem_univ i))

private lemma w522873 {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (c : ℂ) (V : v506607 k) :
    w098123 H (c • V) = ‖c‖ ^ 2 * w098123 H V := by
  unfold w098123
  rw [star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star c = (starRingEnd ℂ) c from rfl, RCLike.mul_conj]; push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

private lemma w472738 {k : ℕ} :
    Continuous fun p : (Fin k → Fin k → ℂ) × v506607 k => w098123 (Matrix.of p.1) p.2 := by
  unfold w098123
  refine Complex.continuous_re.comp ?_
  refine Continuous.dotProduct (by fun_prop) ?_
  exact Continuous.matrix_mulVec (by exact continuous_fst) continuous_snd

private lemma w929053 (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ) (y V : v506607 N) :
    C.v489398 δ φ y V - C.v489398 0 φ y V = δ * (w098123 (Matrix.of (C.w290733 y)) V + w189011 y V) := by
  unfold w109341.v489398
  ring

private lemma w859051 (w819823 : w527779) (C : w109341 N n) (δ : ℝ) {φ : v506607 N → ℝ}
    (hφ : v935088 φ) {X : ℂ → v506607 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.w715738) :
    ContinuousOn (fun z => C.v489398 δ φ (X z) (deriv X z)) (closedBall 0 1) := by
  obtain ⟨H, w069535, w471291⟩ := (w819823 N n C δ φ hφ).1
  have hcomp : ContinuousOn (fun z => H (X z)) (closedBall 0 1) := w069535.comp hX.continuousOn hXC
  refine (w472738.comp_continuousOn (hcomp.prodMk hX.deriv.continuousOn)).congr fun z hz => ?_
  exact ((w471291 (X z) (hXC z hz)).2 (deriv X z))

private lemma w820344 (w819823 : w527779) (w713519 : w010338) (C : w109341 N n) (δ : ℝ)
    {φ : v506607 N → ℝ} (hφ : v935088 φ) {X : ℂ → v506607 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.w715738) :
    IntegrableOn (fun z => 2 / Real.pi * (-Real.log ‖z‖) * C.v489398 δ φ (X z) (deriv X z)) (ball 0 1) := by
  have hc := w859051 w819823 C δ hφ hX hXC
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  refine (w602534.w473157 w713519).mul_bdd
    ((hc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) (c := M) ?_
  exact (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun z hz => hM z (ball_subset_closedBall hz))

theorem w266769 (w819823 : w527779) (w501723 : w915377) (w740395 : w889430) (w254772 : w245994) (C : w109341 N n)
    {δ : ℝ} {φ : v506607 N → ℝ} (hφ : v935088 φ) {Y : ℂ → v506607 N} {e : ℂ → ℂ}
    (hY : AnalyticOnNhd ℂ Y (closedBall 0 1)) (he : AnalyticOnNhd ℂ e (closedBall 0 1))
    (he0 : ∀ z ∈ closedBall (0 : ℂ) 1, e z ≠ 0) (w299347 : ∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ C.w715738)
    (w413901 : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.v668078) :
    (∀ x, (∃ c : ℂ, Y 0 = c • x) → C.v732368 x (fun z => e z • Y z)) ∧
    C.v867252 δ φ (fun z => e z • Y z) = C.v867252 δ φ Y ∧
    w189011 (e 0 • Y 0) (deriv (fun z => e z • Y z) 0) = w189011 (Y 0) (deriv Y 0) := by
  have w512847 : AnalyticOnNhd ℂ (fun z => e z • Y z) (closedBall 0 1) := he.smul hY
  have hZC : ∀ z ∈ closedBall (0 : ℂ) 1, e z • Y z ∈ C.w715738 := fun z hz =>
    (((w740395 N n C.toCone).2.2 (Y z) (w299347 z hz)).1 (e z) (he0 z hz)).1
  have w222497 : ∀ z ∈ ball (0 : ℂ) 1, e z • Y z ∈ C.v668078 := fun z hz =>
    ((w254772 N n C.toPair (Y z) (w299347 z (ball_subset_closedBall hz))).2.2.1 (w413901 z hz)).1 (e z)
      (he0 z (ball_subset_closedBall hz))
  have hd : ∀ z ∈ closedBall (0 : ℂ) 1,
      deriv (fun z => e z • Y z) z = e z • deriv Y z + deriv e z • Y z := fun z hz =>
    deriv_smul (he z hz).differentiableAt (hY z hz).differentiableAt
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  refine ⟨fun x ⟨c, hc⟩ => ⟨⟨fun z hz => (w512847 z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt,
      w222497⟩, ⟨e 0 * c, by simp [hc, mul_smul]⟩, ?_⟩, ?_, ?_⟩
  · have hcont : ContinuousOn (fun z => w142498 (deriv (fun z => e z • Y z) z) / w142498 (e z • Y z)) (closedBall 0 1) :=
      (w086785.comp_continuousOn w512847.deriv.continuousOn).div
        (w086785.comp_continuousOn w512847.continuousOn) fun z hz => (w584023 (hZC z hz).1).ne'
    exact (hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  · obtain ⟨b, hb⟩ := (w819823 N n C δ φ hφ).2.1
    unfold w109341.v867252
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz' := ball_subset_closedBall hz
    simp only
    rw [hd z hz', ((hb (Y z) (w299347 z hz')).2 (deriv Y z)).2.2 (e z) (deriv e z) (he0 z hz')]
  · rw [hd 0 h0]
    exact (((w501723 N 0).2 (Y 0) (w299347 0 h0).1).2 (deriv Y 0)).2.2.2 (e 0) (deriv e 0) (he0 0 h0)

theorem w989208 (w819823 : w527779) (C : w109341 N n) {δ : ℝ} {φ : v506607 N → ℝ}
    (hφ : v935088 φ) {X : ℂ → v506607 N} {b : ℂ → Fin n → v506607 N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hb : AnalyticOnNhd ℂ b (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.w715738)
    (hs : ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.v489398 δ φ (X z) (b z j) ≤ n) :
    ∑ j, Real.circleAverage (fun z => C.v489398 δ φ (X z) (z • b z j)) 0 1 ≤ n := by
  obtain ⟨H, w069535, hH⟩ := (w819823 N n C δ φ hφ).1
  have w825584 : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hcont : ∀ j, ContinuousOn (fun z => C.v489398 δ φ (X z) (z • b z j)) (sphere (0 : ℂ) 1) := by
    intro j
    have w327966 : ContinuousOn X (closedBall (0 : ℂ) 1) := fun z hz => (hX z hz).continuousAt.continuousWithinAt
    have hbc : ContinuousOn b (closedBall (0 : ℂ) 1) := fun z hz => (hb z hz).continuousAt.continuousWithinAt
    have w674471 : ContinuousOn (fun z => H (X z)) (closedBall (0 : ℂ) 1) := w069535.comp w327966 fun z hz => hXC z hz
    have hV : ContinuousOn (fun z : ℂ => z • b z j) (closedBall (0 : ℂ) 1) :=
      continuousOn_id.smul (continuous_apply j |>.comp_continuousOn hbc)
    have hQ := (w472738 (k := N)).comp_continuousOn (w674471.prodMk hV)
    refine (hQ.mono w825584).congr fun z hz => ?_
    rw [(hH (X z) (hXC z (w825584 hz))).2]
    rfl
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      CircleIntegrable (fun z => C.v489398 δ φ (X z) (z • b z j)) 0 1 :=
    fun j _ => (hcont j).circleIntegrable zero_le_one
  rw [← Real.circleAverage_fun_sum hint]
  refine Real.circleAverage_mono_on_of_le_circle ?_ fun z hz => ?_
  · exact (continuousOn_finsetSum _ fun j _ => hcont j).circleIntegrable zero_le_one
  · rw [abs_one] at hz
    have w922698 : ‖z‖ = 1 := by simpa using hz
    have w861617 := hXC z (w825584 hz)
    calc ∑ j, C.v489398 δ φ (X z) (z • b z j) = ∑ j, C.v489398 δ φ (X z) (b z j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(hH (X z) w861617).2, (hH (X z) w861617).2, w522873, w922698, one_pow, one_mul]
      _ ≤ n := hs z hz

theorem w918139 (w819823 : w527779) (w501723 : w915377) (w713519 : w010338) (C : w109341 N n)
    {δ : ℝ} (hδ : 0 ≤ δ) {φ : v506607 N → ℝ} (hφ : v935088 φ) {X : ℂ → v506607 N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.w715738) :
    C.v867252 0 φ X ≤ C.v867252 δ φ X := by
  unfold w109341.v867252
  refine setIntegral_mono_on (w820344 w819823 w713519 C 0 hφ hX hXC)
    (w820344 w819823 w713519 C δ hφ hX hXC) measurableSet_ball fun z hz => ?_
  have w463900 : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) (le_of_lt (by simpa using hz))
  have hw : 0 ≤ 2 / Real.pi * (-Real.log ‖z‖) := mul_nonneg (by positivity) (by linarith)
  have hy := hXC z (ball_subset_closedBall hz)
  have hq : 0 ≤ w098123 (Matrix.of (C.w290733 (X z))) (deriv X z) :=
    (Complex.nonneg_iff.1 ((C.w228863.2.1 (X z) hy).1.dotProduct_mulVec_nonneg (deriv X z))).1
  have hf : 0 ≤ w189011 (X z) (deriv X z) := (((w501723 N 0).2 (X z) hy.1).2 (deriv X z)).2.1
  have hd := w929053 C δ φ (X z) (deriv X z)
  have h2 : C.v489398 0 φ (X z) (deriv X z) ≤ C.v489398 δ φ (X z) (deriv X z) := by
    nlinarith [mul_nonneg hδ (add_nonneg hq hf)]
  exact mul_le_mul_of_nonneg_left h2 hw

theorem w338817 (w819823 : w527779) (C : w109341 N n) {φ : v506607 N → ℝ} (hφ : v935088 φ)
    {X : ℂ → v506607 N} {c : ℂ → Fin n → v506607 C.R} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hc : AnalyticOnNhd ℂ c (closedBall 0 1)) (hB : ∀ z ∈ closedBall (0 : ℂ) 1, C.v359387 (X z) (c z))
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, w142498 (X z) = 1 ∧ Real.exp (-φ (X z)) ≤ v376252 (C.v157218 (X z) (c z))) :
    -Real.log (v376252 (C.v157218 (X 0) (c 0))) + (n + 1) * (C.k + 1) * Real.log (w142498 (X 0)) ≤
      φ (X 0) + C.v867252 0 φ X := by
  have hchar := (w819823 N n C 0 φ hφ).2.2.2 X c hX hc hB
  have hP : ∀ z ∈ sphere (0 : ℂ) |1|, 0 ≤ C.w102475 0 φ (X z) (c z) := by
    intro z hz
    rw [abs_one] at hz
    obtain ⟨h1, h2⟩ := hS z hz
    have hg : 0 < v376252 (C.v157218 (X z) (c z)) := lt_of_lt_of_le (Real.exp_pos _) h2
    have : -φ (X z) ≤ Real.log (v376252 (C.v157218 (X z) (c z))) := (Real.le_log_iff_exp_le hg).2 h2
    simp only [Pair.w102475, h1, Real.log_one]
    linarith
  have hav := Real.circleAverage_nonneg_of_nonneg hP
  rw [hchar]
  simp only [Pair.w102475, add_zero, one_mul, sub_zero] at hav ⊢
  linarith

end w439130.w772194.v795747.w570096
