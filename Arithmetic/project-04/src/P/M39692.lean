import P.M98322
import P.M47531

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194.v795747.w582739

open w439130.w772194.w782822 w439130.w772194.w767960

variable {N n : ℕ}

theorem w572853 (w501723 : w915377) (w740395 : w889430) (w862032 : w563808) {C : w109341 N n} {δ : ℝ}
    {φ : v506607 N → ℝ} {h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ} (hc : C.w250652 δ φ h) :
    ∃ β : ℕ, 1 ≤ β ∧ ∀ (X : ℂ → v506607 N) (η : ℂ → v506607 C.R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z →
      η z ≠ 0 → X z ∈ C.w715738 →
        -(β : ℝ) * w189011 (X z) (deriv X z) ≤ w292380 (fun t => Real.log (w098123 (w177019 h (X t)) (η t))) z 1 := by
  set K : Set (v506607 N) := {y ∈ C.w715738 | w142498 y = 1} with w423438
  have hK : IsCompact K := (w740395 N n C.toCone).1
  have h0 : (0 : v506607 N) ∉ K := fun h => h.1.1 rfl
  have w883164 : ∀ y ∈ K, (Matrix.of ((fun y : v506607 N => fun i j => w177019 h y i j) y)).PosDef := by
    intro y hy
    have hy' := (hc y hy.1 hy.2).1
    have he : Matrix.of ((fun y : v506607 N => fun i j => w177019 h y i j) y) =
        Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (h i j) := by
      rw [← w195253 h hy.2]
      rfl
    rw [he]
    exact hy'
  have w269974 : ∀ (a : ℂ) (y : v506607 N), a ≠ 0 →
      (fun y : v506607 N => fun i j => w177019 h y i j) (a • y) = (fun y : v506607 N => fun i j => w177019 h y i j) y := by
    intro a y ha
    simp only [w595330 h ha y]
  obtain ⟨b, hb, hB⟩ := w862032 N C.R (fun y => fun i j => w177019 h y i j) K (w177090 h) w269974 hK h0 w883164
  refine ⟨⌈b⌉₊ + 1, le_add_self, fun X η z hX hη w741803 w861617 => ?_⟩
  refine le_trans (b := -b * w189011 (X z) (deriv X z)) ?_ ?_
  · have hf : 0 ≤ w189011 (X z) (deriv X z) := (((w501723 N 0).2 (X z) w861617.1).2 (deriv X z)).2.1
    have : b ≤ ((⌈b⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil b]
    nlinarith
  have hpos : 0 < w142498 (X z) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp w861617.1
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
      (Finset.single_le_sum (f := fun j => ‖X z j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  set a : ℂ := (((Real.sqrt (w142498 (X z)))⁻¹ : ℝ) : ℂ) with ha
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact_mod_cast (inv_pos.mpr (Real.sqrt_pos.mpr hpos)).ne'
  have hmem : a • X z ∈ K := by
    refine ⟨((w740395 N n C.toCone).2.2 (X z) w861617).1 a ha0 |>.1, ?_⟩
    simp only [w142498, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    rw [← Finset.mul_sum, ha, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hpos.le]
    exact inv_mul_cancel₀ hpos.ne'
  exact hB X η z hX hη w741803 ⟨a, hmem⟩

end w439130.w772194.v795747.w582739
