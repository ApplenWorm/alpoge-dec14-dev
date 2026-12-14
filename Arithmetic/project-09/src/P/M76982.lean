import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace w439130.w772194.w438592.w246810.w496654

open MvPolynomial

variable {N : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

def v882934 (P : ι → MvPolynomial (Fin N) ℂ) (y : v506607 N) : Matrix ι (Fin N) ℂ :=
  Matrix.of fun m i => eval y (pderiv i (P m))

theorem v271743 (p : MvPolynomial (Fin N) ℂ) : Continuous fun y : v506607 N => eval y p :=
  MvPolynomial.continuous_eval p

omit [Fintype ι] in
theorem w364937 (P : ι → MvPolynomial (Fin N) ℂ) : Continuous (v882934 P) :=
  continuous_pi fun m => continuous_pi fun i => v271743 (pderiv i (P m))

theorem w079593 (p : MvPolynomial (Fin N) ℂ) {X : ℂ → v506607 N} {V : v506607 N} {t : ℂ}
    (h : HasDerivAt X V t) : HasDerivAt (fun s => eval (X s) p) (w466165 p (X t) ⬝ᵥ V) t := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have e : w466165 (C a) (X t) ⬝ᵥ V = 0 := by
      unfold w466165
      simp [dotProduct]
    simp only [eval_C, e]
    exact hasDerivAt_const t a
  | add p q hp hq =>
    simp only [map_add]
    convert hp.add hq using 1
    simp [w466165, dotProduct, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hj : HasDerivAt (fun s => X s j) (V j) t := hasDerivAt_pi.1 h j
    simp only [map_mul, eval_X]
    convert hp.mul hj using 1
    simp only [w466165, dotProduct, pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, eval_X, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul]
    simp [apply_ite (eval (X t)), mul_comm, mul_left_comm]

omit [Fintype ι] in
theorem w035232 (P : ι → MvPolynomial (Fin N) ℂ) {X : ℂ → v506607 N} {V : v506607 N} {t : ℂ}
    (h : HasDerivAt X V t) : HasDerivAt (fun s m => eval (X s) (P m)) (v882934 P (X t) *ᵥ V) t :=
  hasDerivAt_pi.2 fun m => w079593 (P m) h

theorem w144652 (P : κ → ι → MvPolynomial (Fin N) ℂ) {X : ℂ → v506607 N} {z : ℂ}
    (h : AnalyticAt ℂ X z) : AnalyticAt ℂ (fun s a m => eval (X s) (P a m)) z := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [h.eventually_analyticAt] with s hs
  exact (hasDerivAt_pi.2 fun a => w035232 (P a) hs.differentiableAt.hasDerivAt).differentiableAt

end w439130.w772194.w438592.w246810.w496654
