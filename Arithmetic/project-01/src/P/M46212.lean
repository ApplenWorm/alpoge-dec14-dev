import P.M61363

noncomputable section

open Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace w439130.w772194.w584738

theorem w522873 {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (a : ℂ) (V : v506607 k) :
    w098123 H (a • V) = ‖a‖ ^ 2 * w098123 H V := by
  simp only [w098123, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

theorem w315229 {k : ℕ} (c : Fin k → Fin k → ℂ) (V : v506607 k) :
    w098123 (Matrix.of fun i j => (c i j + star (c j i)) / 2) V = w098123 (Matrix.of c) V := by
  have key : ∀ i j, (star (V i) * ((c i j + star (c j i)) / 2 * V j)).re
      = ((star (V i) * (c i j * V j)).re + (star (V j) * (c j i * V i)).re) / 2 := by
    intro i j
    have h2 : (star (V i) * (star (c j i) * V j)).re = (star (V j) * (c j i * V i)).re := by
      rw [← Complex.conj_re]; congr 1; simp; ring
    rw [← h2, show star (V i) * ((c i j + star (c j i)) / 2 * V j)
      = (star (V i) * (c i j * V j) + star (V i) * (star (c j i) * V j)) / 2 by ring]
    simp [Complex.div_ofNat_re]
  simp only [w098123, dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum, Complex.re_sum, Pi.star_apply, key]
  simp only [add_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => (star (V j) * (c j i * V i)).re / 2)]
  simp only [← Finset.sum_add_distrib]
  congr 1; ext i; congr 1; ext j; ring

theorem w524151 {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.PosDef) {V : v506607 k} (hV : V ≠ 0) :
    0 < w098123 H V :=
  (Complex.pos_iff.mp (hH.dotProduct_mulVec_pos hV)).1

private theorem w340076 {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.IsHermitian) (V : v506607 k) :
    star V ⬝ᵥ H *ᵥ V = (w098123 H V : ℂ) := by
  have h := hH.star_dotProduct_mulVec_comm V V
  apply Complex.ext
  · simp [w098123]
  · have := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at this
    simp only [Complex.ofReal_im]
    linarith

theorem w643519 {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.IsHermitian) (V : v506607 k) :
    star (H *ᵥ V) ⬝ᵥ V = (w098123 H V : ℂ) := by
  rw [star_mulVec, hH.eq, ← dotProduct_mulVec, w340076 hH]

theorem w188786 {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.PosDef) (V : v506607 k) :
    w098123 H⁻¹ (H *ᵥ V) = w098123 H V := by
  have hu : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have : H⁻¹ *ᵥ (H *ᵥ V) = V := by rw [mulVec_mulVec, nonsing_inv_mul H hu, one_mulVec]
  unfold w098123
  rw [this, w643519 hH.isHermitian, Complex.ofReal_re]
  rfl

theorem w764778 {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.PosDef) (l V : v506607 k) :
    ‖star l ⬝ᵥ V‖ ^ 2 ≤ w098123 H V * w098123 H⁻¹ l := by
  have hu : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have w916062 : H⁻¹.IsHermitian := hH.isHermitian.inv
  set μ := H⁻¹ *ᵥ l
  have h1 : star μ ⬝ᵥ H *ᵥ V = star l ⬝ᵥ V := by
    rw [star_mulVec, w916062.eq, ← dotProduct_mulVec, mulVec_mulVec, nonsing_inv_mul H hu, one_mulVec]
  have h2 : w098123 H μ = w098123 H⁻¹ l := by
    have : H *ᵥ μ = l := by rw [mulVec_mulVec, mul_nonsing_inv H hu, one_mulVec]
    unfold w098123; rw [this, star_mulVec, w916062.eq, ← dotProduct_mulVec]
  have cs := hH.star_dotProduct_mulVec_mul_le μ V
  rw [h1, w340076 hH.isHermitian, w340076 hH.isHermitian, h2, Complex.star_def,
    Complex.conj_mul'] at cs
  have := (Complex.le_def.mp cs).1
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at this
  linarith

private theorem w989557 {N : ℕ} (w : v506607 N) : (w142498 w : ℂ) = star w ⬝ᵥ w := by
  simp only [w142498, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
  push_cast; rfl

private theorem w844523 {N : ℕ} (a : ℂ) (w : v506607 N) : w142498 (a • w) = ‖a‖ ^ 2 * w142498 w := by
  simp only [w142498, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem w074070 {N : ℕ} {x : v506607 N} (hx : x ≠ 0) (V : v506607 N) (a : ℂ) :
    w142498 (a • (V - ((star x ⬝ᵥ V) / (w142498 x : ℂ)) • x)) = w142498 (a • x) * w189011 x V := by
  have hnx : 0 < w142498 x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2) (Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2)
      (fun i _ => by positivity) (Finset.mem_univ i))
  rw [w844523, w844523, w189011]
  have hsub : w142498 (V - ((star x ⬝ᵥ V) / (w142498 x : ℂ)) • x) = w142498 V - ‖star x ⬝ᵥ V‖ ^ 2 / w142498 x := by
    apply Complex.ofReal_injective
    have hpV : star V ⬝ᵥ x = star (star x ⬝ᵥ V) := by
      rw [star_dotProduct]
    have hn : (w142498 x : ℂ) ≠ 0 := by exact_mod_cast hnx.ne'
    rw [w989557]
    simp only [star_sub, star_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, hpV, ← w989557]
    push_cast
    rw [← Complex.conj_mul', star_div₀, Complex.star_def, Complex.conj_ofReal]
    field_simp
    ring
  rw [hsub]
  field_simp

theorem w838562 (y V : v506607 1) : w189011 y V = 0 := by
  simp [w189011, w142498, dotProduct, mul_pow]

end w439130.w772194.w584738
