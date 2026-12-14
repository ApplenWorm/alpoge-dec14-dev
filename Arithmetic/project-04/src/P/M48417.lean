import P.M61363
import P.M89577
import P.M47531
import P.M37748

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194.w123129

open w782822

variable {N n R : ℕ}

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

theorem w073298 {C : w109341 N n} {δ : ℝ} {φ : v506607 N → ℝ} {e : ℕ}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ}
    (w740395 : w889430) (hc : C.w250652 δ φ e σ c) :
    ∀ y ∈ C.w715738, ∀ i, C.v864413 y fun l => MvPolynomial.eval y (σ i l) := by
  intro y hy i
  obtain ⟨r, hr, w247376⟩ := w933357 hy.1
  have hr0 : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.mpr hr).ne'
  have hu : ((r⁻¹ : ℝ) : ℂ) • y ∈ C.w715738 := (((w740395 N n C.toCone).2.2 y hy).1 _ hr0).1
  have htu := (hc.2 _ hu w247376).1 i
  have w227885 : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have w722735 := (((w740395 N n C.toCone).2.2 _ hu).1 _ w227885).2 _ htu
  have w003997 : ((r : ℝ) : ℂ) • ((r⁻¹ : ℝ) : ℂ) • y = y := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_smul]
  rw [w003997] at w722735
  intro j
  have h := w722735 j
  simp only [w141243.w310208 (hc.1 i _)] at h
  have w462571 : (((r⁻¹ : ℝ) : ℂ)) ^ e ≠ 0 := pow_ne_zero _ hr0
  have h' : ((r⁻¹ : ℝ) : ℂ) ^ e * (w466165 (C.eqn j) y ⬝ᵥ fun l => MvPolynomial.eval y (σ i l)) = 0 := by
    rw [← h]
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  exact (mul_eq_zero.mp h').resolve_left w462571

theorem w892999 (w740395 : w889430) {C : w109341 N n} {δ : ℝ} {φ : v506607 N → ℝ} {e : ℕ}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ}
    (hc : C.w250652 δ φ e σ c) {T : ℝ} {X : ℂ → v506607 N} {B : ℂ → Fin n → v506607 N}
    {L : ℂ → Fin (n + 1) → v506607 N} (hX : C.w369756 T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (Matrix.of (w364656 σ c L X z)).PosDef := by
  have hy : X z ∈ C.w715738 := (hX.1 z hz).1.1
  obtain ⟨r, hr, w247376⟩ := w933357 hy.1
  have hr0 : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.mpr hr).ne'
  have hu : ((r⁻¹ : ℝ) : ℂ) • X z ∈ C.w715738 := (((w740395 N n C.toCone).2.2 _ hy).1 _ hr0).1
  have hpos := (hc.2 _ hu w247376).2.2.1
  have w970366 : w177019 c (X z) = Matrix.of fun i j =>
      MvPolynomial.eval (fun p => (((r⁻¹ : ℝ) : ℂ) • X z) p.1 * star ((((r⁻¹ : ℝ) : ℂ) • X z) p.2)) (c i j) := by
    rw [← w767960.w595330 c hr0 (X z), w767960.w195253 c w247376]
  have hinj : Function.Injective (v812463 σ L X z).mulVec := by
    intro w w' h
    by_contra w713276
    exact w141243.w990412 w740395 hc hX hz (sub_ne_zero.mpr w713276)
      (by rw [Matrix.mulVec_sub, h, sub_self])
  have hP := Matrix.PosDef.conjTranspose_mul_mul_same (w970366 ▸ hpos) hinj
  convert hP using 1
  ext a b
  rfl

end w439130.w772194.w123129
