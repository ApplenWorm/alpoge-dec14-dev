import P.M61363
import P.M89577

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194.w443574

open w782822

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

theorem w092635 {C : w109341 N n} {δ : ℝ} {φ : v506607 N → ℝ} {R e : ℕ} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ}
    {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.w250652 δ φ e σ c) {T : ℝ} {X : ℂ → v506607 N}
    {B : ℂ → Fin n → v506607 N} {L : ℂ → Fin (n + 1) → v506607 N} (hX : C.w369756 T X B L)
    (h1 : ∀ z ∈ sphere (0 : ℂ) 1, w142498 (X z) = 1) :
    AnalyticOnNhd ℝ (w364656 σ c L X) (sphere 0 1) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (w364656 σ c L X z)).PosDef := by
  have w093696 : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ X z := hX.2.1.1
  have w364312 : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ L z := hX.2.2.2.1
  constructor
  · intro z hz
    have w100591 : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have w327966 : ∀ l, AnalyticAt ℝ (fun t => X t l) z := fun l =>
      (((ContinuousLinearMap.proj l : v506607 N →L[ℂ] ℂ).analyticAt _).comp (w093696 z w100591)).restrictScalars
    have hLc : ∀ a l, AnalyticAt ℝ (fun t => L t a l) z := fun a l =>
      (((ContinuousLinearMap.proj l : v506607 N →L[ℂ] ℂ).analyticAt _).comp
        (((ContinuousLinearMap.proj a : (Fin (n + 1) → v506607 N) →L[ℂ] v506607 N).analyticAt _).comp
          (w364312 z w100591))).restrictScalars
    have w160903 : ∀ i a, AnalyticAt ℝ (fun t => v812463 σ L X t i a) z := fun i a => by
      simp only [v812463, Matrix.of_apply, dotProduct]
      exact w025766 _ fun l _ => (hLc _ l).fun_mul (w274650 (g := fun m t => X t m) w327966 (σ i l))
    have w654061 : AnalyticAt ℝ (fun t => ((w142498 (X t) : ℝ) : ℂ)) z := by
      simp only [w982883]
      exact w025766 _ fun l _ => (w327966 l).fun_mul (w665247 (w327966 l))
    have w713276 : ((w142498 (X z) : ℝ) : ℂ) ≠ 0 := by simp [h1 z hz]
    have w167635 : ∀ p : Fin N × Fin N,
        AnalyticAt ℝ (fun t => X t p.1 * star (X t p.2) / ((w142498 (X t) : ℝ) : ℂ)) z := fun p =>
      ((w327966 p.1).fun_mul (w665247 (w327966 p.2))).fun_div w654061 w713276
    have w632393 : ∀ i k, AnalyticAt ℝ (fun t => w177019 c (X t) i k) z := by
      intro i k
      have h := w274650 (g := fun p t => X t p.1 * star (X t p.2) / ((w142498 (X t) : ℝ) : ℂ)) w167635 (c i k)
      beta_reduce at h
      unfold w177019
      simp only [Matrix.of_apply]
      exact h
    refine AnalyticAt.pi fun a => AnalyticAt.pi fun b => ?_
    simp only [w364656, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact w025766 _ fun k _ =>
      (w025766 _ fun i _ => (w665247 (w160903 i a)).fun_mul (w632393 i k)).fun_mul (w160903 k b)
  · intro z hz
    have w100591 : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    have hfr := hX.1 z w100591
    obtain ⟨_, w477261, hpos, _⟩ := hc.2 (X z) hfr.1.1 (h1 z hz)
    have w970366 : w177019 c (X z) =
        Matrix.of fun i j => MvPolynomial.eval (fun p => X z p.1 * star (X z p.2)) (c i j) := by
      ext i j
      simp [w177019, h1 z hz]
    have w579418 : ∀ w : Fin n → ℂ, (v812463 σ L X z).mulVec w = 0 → w = 0 := by
      intro w hw
      set ℓ : v506607 N := ∑ a, w a • L z a.succ with w832117
      have hℓ : ∀ i, ℓ ⬝ᵥ (fun l => MvPolynomial.eval (X z) (σ i l)) = 0 := by
        intro i
        have hi := congrFun hw i
        simp only [Matrix.mulVec, v812463, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
        rw [w832117, sum_dotProduct]
        simp only [smul_dotProduct, smul_eq_mul]
        rw [← hi]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [dotProduct]
        ring
      have w591091 : ∀ V ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval (X z) (σ i l)),
          ℓ ⬝ᵥ V = 0 := by
        intro V hV
        induction hV using Submodule.span_induction with
        | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hℓ i
        | zero => simp
        | add x y _ _ hx hy => simp [dotProduct_add, hx, hy]
        | smul a x _ hx => simp [dotProduct_smul, hx]
      funext b
      have htan : C.v864413 (X z) (B z b) := by
        simpa using hfr.1.2.1 b.succ
      have h0 := w591091 _ (w477261 _ htan)
      rw [w832117, sum_dotProduct] at h0
      have w637352 : ∀ a, L z a.succ ⬝ᵥ B z b = if a = b then 1 else 0 := by
        intro a
        simpa [Fin.succ_inj] using hfr.2 a.succ b.succ
      simp only [smul_dotProduct, w637352, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
      simpa using h0
    have hinj : Function.Injective (v812463 σ L X z).mulVec := by
      intro w w' h
      have := w579418 (w - w') (by rw [Matrix.mulVec_sub, h, sub_self])
      exact sub_eq_zero.mp this
    have hP := Matrix.PosDef.conjTranspose_mul_mul_same (w970366 ▸ hpos) hinj
    convert hP using 1
    ext a b
    rfl


end w439130.w772194.w443574
