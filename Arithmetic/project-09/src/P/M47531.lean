import P.M61363
import P.M89577

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194.w767960

open w782822

variable {N R : ℕ}

private theorem w124187 (a : ℂ) (y : v506607 N) : w142498 (a • y) = ‖a‖ ^ 2 * w142498 y := by
  simp only [w142498, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem w584023 {y : v506607 N} (hy : y ≠ 0) : 0 < w142498 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem w595330 (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {a : ℂ} (ha : a ≠ 0) (y : v506607 N) :
    w177019 c (a • y) = w177019 c y := by
  have key : (fun p : Fin N × Fin N => (a • y) p.1 * star ((a • y) p.2) / (w142498 (a • y) : ℂ)) =
      fun p => y p.1 * star (y p.2) / (w142498 y : ℂ) := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', w124187]
    push_cast
    have hn : (‖a‖ : ℂ) ^ 2 = a * star a := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    have ha' : a * star a ≠ 0 := mul_ne_zero ha (star_ne_zero.mpr ha)
    rw [hn, show a * y p.1 * (star a * star (y p.2)) = a * star a * (y p.1 * star (y p.2)) by ring,
      mul_div_mul_left _ _ ha']
  ext i j
  simp only [w177019, Matrix.of_apply, key]

theorem w195253 (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) {y : v506607 N} (hy : w142498 y = 1) :
    w177019 c y = Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j) := by
  ext i j
  simp [w177019, hy]

theorem w177090 (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) :
    ContDiffOn ℝ ∞ (fun y : v506607 N => fun i j => w177019 c y i j) {0}ᶜ := by
  have w167635 : ∀ p : Fin N × Fin N,
      ContDiffOn ℝ ∞ (fun y : v506607 N => y p.1 * star (y p.2) / (w142498 y : ℂ)) {0}ᶜ := by
    intro p
    have h2 : ContDiff ℝ ∞ (fun y : v506607 N => y p.2) := contDiff_apply ℝ ℂ p.2
    have h1 : ContDiff ℝ ∞ (fun y : v506607 N => y p.1 * star (y p.2)) :=
      (contDiff_apply ℝ ℂ p.1).mul (Complex.conjCLE.contDiff.comp h2)
    have hn : ContDiff ℝ ∞ (w142498 : v506607 N → ℝ) :=
      ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
    have hinv : ContDiffOn ℝ ∞ (fun y : v506607 N => (w142498 y)⁻¹) {0}ᶜ :=
      hn.contDiffOn.inv fun y hy => (w584023 hy).ne'
    refine (hinv.smul h1.contDiffOn).congr fun y _ => ?_
    simp [div_eq_mul_inv, Complex.real_smul, mul_comm]
  have w000881 : ∀ P : MvPolynomial (Fin N × Fin N) ℂ, ContDiffOn ℝ ∞
      (fun y : v506607 N => MvPolynomial.eval (fun p => y p.1 * star (y p.2) / (w142498 y : ℂ)) P) {0}ᶜ := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simpa using contDiffOn_const
    | add P Q hP hQ => simpa using hP.add hQ
    | mul_X P p hP => simpa using hP.mul (w167635 p)
  exact contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => w000881 (c i j)

end w439130.w772194.w767960
