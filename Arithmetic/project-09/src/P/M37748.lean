import P.M61363
import P.M89577

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194.w141243

open w782822

variable {N n : ℕ}

theorem w310208 {P : MvPolynomial (Fin N) ℂ} {e : ℕ} (hP : P.IsHomogeneous e) (a : ℂ)
    (y : v506607 N) : MvPolynomial.eval (a • y) P = a ^ e * MvPolynomial.eval y P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i ∈ d.support, d i = e := by
    have h := hP (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [w795580]
  ring

theorem w990412 (w740395 : w889430) {C : w109341 N n} {δ : ℝ} {φ : v506607 N → ℝ} {R e : ℕ}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ}
    (hc : C.w250652 δ φ e σ c) {T : ℝ} {X : ℂ → v506607 N} {B : ℂ → Fin n → v506607 N}
    {L : ℂ → Fin (n + 1) → v506607 N} (hX : C.w369756 T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    {w : Fin n → ℂ} (hw : w ≠ 0) : (v812463 σ L X z).mulVec w ≠ 0 := by
  intro h0
  apply hw
  have hframe := (hX.1 z hz).1
  have w637352 := (hX.1 z hz).2
  have hy : X z ∈ C.w715738 := hframe.1
  have hpos : 0 < w142498 (X z) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy.1
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
      (Finset.single_le_sum (f := fun j => ‖X z j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  set a : ℂ := (((Real.sqrt (w142498 (X z)))⁻¹ : ℝ) : ℂ) with ha
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact_mod_cast (inv_pos.mpr (Real.sqrt_pos.mpr hpos)).ne'
  have w269974 := ((w740395 N n C.toCone).2.2 (X z) hy).1 a ha0
  have hnorm : w142498 (a • X z) = 1 := by
    simp only [w142498, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    rw [← Finset.mul_sum, ha, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hpos.le]
    exact inv_mul_cancel₀ hpos.ne'
  have w632393 := hc.2 (a • X z) w269974.1 hnorm
  set ℓ : v506607 N := ∑ b, w b • L z b.succ with hℓ
  have w303175 : ∀ v : v506607 N, ℓ ⬝ᵥ v = ∑ b, w b * (L z b.succ ⬝ᵥ v) := by
    intro v
    simp only [hℓ, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring
  have hσ : ∀ i, ℓ ⬝ᵥ (fun l => MvPolynomial.eval (a • X z) (σ i l)) = 0 := by
    intro i
    have w890153 : (fun l => MvPolynomial.eval (a • X z) (σ i l)) = a ^ e • fun l => MvPolynomial.eval (X z) (σ i l) :=
      funext fun l => w310208 (hc.1 i l) a (X z)
    rw [w890153, dotProduct_smul, w303175]
    have hi := congrFun h0 i
    simp only [Matrix.mulVec, v812463, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
    simp only [dotProduct, smul_eq_mul]
    rw [show (∑ b, w b * ∑ l, L z b.succ l * MvPolynomial.eval (X z) (σ i l)) =
      ∑ b, (∑ l, L z b.succ l * MvPolynomial.eval (X z) (σ i l)) * w b from
        Finset.sum_congr rfl fun b _ => mul_comm _ _, hi, mul_zero]
  let f : v506607 N →ₗ[ℂ] ℂ :=
    { toFun := fun v => ℓ ⬝ᵥ v
      map_add' := fun u v => dotProduct_add ℓ u v
      map_smul' := fun r v => by simp [dotProduct_smul] }
  have w441061 : ∀ V, C.v864413 (a • X z) V → ℓ ⬝ᵥ V = 0 := by
    intro V hV
    have hmem := w632393.2.1 V hV
    have hle : Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval (a • X z) (σ i l)) ≤ LinearMap.ker f :=
      Submodule.span_le.mpr fun v ⟨i, hi⟩ => by
        rw [← hi]
        exact hσ i
    exact hle hmem
  funext b
  have hB : C.v864413 (X z) (B z b) := by
    have := hframe.2.1 b.succ
    simpa using this
  have h1 := w441061 (B z b) (w269974.2 _ hB)
  rw [w303175] at h1
  rw [Finset.sum_eq_single b] at h1
  · have w917417 := w637352 b.succ b.succ
    simp only [Fin.cons_succ, ite_true] at w917417
    rw [w917417, mul_one] at h1
    exact h1
  · intro b' _ hb'
    have w917417 := w637352 b'.succ b.succ
    simp only [Fin.cons_succ, Fin.succ_inj, hb', ite_false] at w917417
    rw [w917417, mul_zero]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

end w439130.w772194.w141243
