import P.M73876
import P.M47531

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194.v795747.w133504

open w439130.w772194.w782822 (w177019)
open w439130.w772194.w767960 w439130.w772194.v795747.w834107

variable {N n : ℕ}

private theorem w665247 {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (fun t => star (f t)) z := by
  have h := (Complex.conjCLE.toContinuousLinearMap.analyticAt (f z)).comp hf
  convert h using 1
  funext t
  simp

private theorem w025766 {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) z) : AnalyticAt ℝ (fun t => ∑ i ∈ s, f i t) z := by
  have h := Finset.analyticAt_sum s hf
  simpa [Finset.sum_fn] using h

private theorem w274650 {ι : Type} {g : ι → ℂ → ℂ} {z : ℂ} (hg : ∀ i, AnalyticAt ℝ (g i) z)
    (p : MvPolynomial ι ℂ) : AnalyticAt ℝ (fun t => MvPolynomial.eval (fun i => g i t) p) z := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (analyticAt_const : AnalyticAt ℝ (fun _ : ℂ => a) z)
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (hg i)

private theorem w982883 (y : v506607 N) : ((w142498 y : ℝ) : ℂ) = ∑ l, y l * star (y l) := by
  simp only [w142498, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private theorem w124187 (a : ℂ) (y : v506607 N) : w142498 (a • y) = ‖a‖ ^ 2 * w142498 y := by
  simp only [w142498, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem w584023 {y : v506607 N} (hy : y ≠ 0) : 0 < w142498 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩

private theorem w933357 {y : v506607 N} (hy : y ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ w142498 (((r⁻¹ : ℝ) : ℂ) • y) = 1 := by
  have hp := w584023 hy
  refine ⟨Real.sqrt (w142498 y), Real.sqrt_pos.mpr hp, ?_⟩
  rw [w124187, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hp), inv_pow,
    Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

private theorem w930812 {C : Pair N n} {T : ℝ} {X : ℂ → v506607 N} {c : ℂ → Fin n → v506607 C.R}
    {L : ℂ → Fin (n + 1) → v506607 C.P} (hX : C.w362971 T X c L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    Function.Injective (v812463 C.value L X z).mulVec := by
  have w579418 : ∀ w : Fin n → ℂ, (v812463 C.value L X z).mulVec w = 0 → w = 0 := by
    intro w hw
    set ℓ : v506607 C.P := ∑ a, w a • L z a.succ with w832117
    have hℓ : ∀ i, ℓ ⬝ᵥ (fun l => MvPolynomial.eval (X z) (C.value i l)) = 0 := by
      intro i
      have hi := congrFun hw i
      simp only [Matrix.mulVec, v812463, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
      rw [w832117, sum_dotProduct]
      simp only [smul_dotProduct, smul_eq_mul]
      rw [← hi]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [dotProduct]
      ring
    funext b
    have w895817 : ℓ ⬝ᵥ v279246 C.value (X z) (c z b) = 0 := by
      simp only [v279246, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := hℓ i
      simp only [dotProduct] at this
      calc ∑ l, ℓ l * (c z b i * MvPolynomial.eval (X z) (C.value i l))
          = c z b i * ∑ l, ℓ l * MvPolynomial.eval (X z) (C.value i l) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [this, mul_zero]
    have w637352 : ∀ a, L z a.succ ⬝ᵥ v279246 C.value (X z) (c z b) = if a = b then 1 else 0 := by
      intro a
      have h := (hX.1 z hz).2 a.succ b.succ
      simpa [Pair.v157218, Fin.succ_inj] using h
    rw [w832117, sum_dotProduct] at w895817
    simp only [smul_dotProduct, w637352, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at w895817
    simpa using w895817
  intro w w' h
  have := w579418 (w - w') (by rw [Matrix.mulVec_sub, h, sub_self])
  exact sub_eq_zero.mp this

theorem w944195 (w740395 : w889430) {C : w109341 N n} {δ : ℝ} {φ : v506607 N → ℝ}
    {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.w250652 δ φ h) {T : ℝ}
    {X : ℂ → v506607 N} {c : ℂ → Fin n → v506607 C.R} {L : ℂ → Fin (n + 1) → v506607 C.P} (hX : C.w362971 T X c L) :
    AnalyticOnNhd ℝ (w364656 C.value h L X) (sphere 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (w364656 C.value h L X z)).PosDef := by
  have w093696 : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ X z := hX.2.1.1
  have w364312 : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ L z := hX.2.2.2.1
  constructor
  · intro z hz
    have w100591 : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have w327966 : ∀ l, AnalyticAt ℝ (fun t => X t l) z := fun l =>
      (((ContinuousLinearMap.proj l : v506607 N →L[ℂ] ℂ).analyticAt _).comp (w093696 z w100591)).restrictScalars
    have hLc : ∀ a l, AnalyticAt ℝ (fun t => L t a l) z := fun a l =>
      (((ContinuousLinearMap.proj l : v506607 C.P →L[ℂ] ℂ).analyticAt _).comp
        (((ContinuousLinearMap.proj a : (Fin (n + 1) → v506607 C.P) →L[ℂ] v506607 C.P).analyticAt _).comp
          (w364312 z w100591))).restrictScalars
    have w160903 : ∀ i a, AnalyticAt ℝ (fun t => v812463 C.value L X t i a) z := fun i a => by
      simp only [v812463, Matrix.of_apply, dotProduct]
      exact w025766 _ fun l _ =>
        (hLc _ l).fun_mul (w274650 (g := fun m t => X t m) w327966 (C.value i l))
    have w654061 : AnalyticAt ℝ (fun t => ((w142498 (X t) : ℝ) : ℂ)) z := by
      simp only [w982883]
      exact w025766 _ fun l _ => (w327966 l).fun_mul (w665247 (w327966 l))
    have w713276 : ((w142498 (X z) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (w584023 (hX.1 z w100591).1.1).ne'
    have w167635 : ∀ p : Fin N × Fin N,
        AnalyticAt ℝ (fun t => X t p.1 * star (X t p.2) / ((w142498 (X t) : ℝ) : ℂ)) z := fun p =>
      ((w327966 p.1).fun_mul (w665247 (w327966 p.2))).fun_div w654061 w713276
    have w632393 : ∀ i k, AnalyticAt ℝ (fun t => w177019 h (X t) i k) z := by
      intro i k
      have h := w274650 (g := fun p t => X t p.1 * star (X t p.2) / ((w142498 (X t) : ℝ) : ℂ)) w167635 (h i k)
      beta_reduce at h
      unfold w177019
      simp only [Matrix.of_apply]
      exact h
    refine AnalyticAt.pi fun a => AnalyticAt.pi fun b => ?_
    simp only [w364656, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact w025766 _ fun k _ =>
      (w025766 _ fun i _ => (w665247 (w160903 i a)).fun_mul (w632393 i k)).fun_mul (w160903 k b)
  · intro z hz
    have hy : X z ∈ C.w715738 := (hX.1 z hz).1
    obtain ⟨r, hr, w247376⟩ := w933357 hy.1
    have hr0 : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.mpr hr).ne'
    have hu : ((r⁻¹ : ℝ) : ℂ) • X z ∈ C.w715738 := (((w740395 N n C.toCone).2.2 _ hy).1 _ hr0).1
    have hpos := (hc _ hu w247376).1
    have w970366 : w177019 h (X z) = Matrix.of fun i j =>
        MvPolynomial.eval (fun p => (((r⁻¹ : ℝ) : ℂ) • X z) p.1 * star ((((r⁻¹ : ℝ) : ℂ) • X z) p.2)) (h i j) := by
      rw [← w595330 h hr0 (X z), w195253 h w247376]
    have hP := Matrix.PosDef.conjTranspose_mul_mul_same (w970366 ▸ hpos) (w930812 hX hz)
    convert hP using 1
    ext a b
    rfl

end w439130.w772194.v795747.w133504
