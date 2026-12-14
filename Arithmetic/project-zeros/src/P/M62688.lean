module

public import P.M99299

@[expose] public section

noncomputable section

namespace w920300.w403676.v375591

open w357961 w357961.w904492 w903466

theorem w642300 {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} (hM : M.v296260 = 1) {k' : ℕ} (D' : w904492.v999155 M k')
    (hk' : 2 ≤ k') {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hoff : D'.w932892 (w110438 g)) :
    √(w225675 (((k' : NNReal))⁻¹ • D'.v565840.v892529 (w110438 g)) ^ 2 + D'.v565840.w545985 D'.v565840 / (k' : ℝ) ^ 2 -
        2 * D'.v565840.v748064 g (((k' : NNReal))⁻¹ • D'.v565840.v892529 (w110438 g)) / (k' : ℝ)) = 0 := by
  have w532320 : (0 : ℝ) < k' := by exact_mod_cast (show 0 < k' by omega)
  have hp : w110438 g ≠ 0 := by
    intro h
    apply hg
    simp only [w110438, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2]
    ring
  have h1 := w904492.w177853 D' hk' hg hoff (k' : NNReal) (by simp) (by positivity) D'.v565840
  have h3 : D'.v565840.w545985 D'.v565840 = w225675 (D'.v565840.v892529 (w110438 g)) ^ 2 := w569116.w439138 D'.v565840 hp
  have h2 : w225675 (((k' : NNReal))⁻¹ • D'.v565840.v892529 (w110438 g)) =
      (k' : ℝ)⁻¹ * w225675 (D'.v565840.v892529 (w110438 g)) := by
    rw [w889675]
    simp
  rw [Real.sqrt_eq_zero']
  rw [h2]
  rw [h3] at h1 ⊢
  simp only [NNReal.coe_natCast] at h1
  set N := w225675 (D'.v565840.v892529 (w110438 g))
  set C := D'.v565840.v748064 g (((k' : NNReal))⁻¹ • D'.v565840.v892529 (w110438 g))
  have h4 : N ^ 2 / (k' : ℝ) ^ 2 ≤ C / k' := by
    rw [show N ^ 2 / (k' : ℝ) ^ 2 = N ^ 2 / k' / k' by ring]
    exact div_le_div_of_nonneg_right h1 w532320.le
  have h5 : ((k' : ℝ)⁻¹ * N) ^ 2 = N ^ 2 / (k' : ℝ) ^ 2 := by
    field_simp
  rw [h5]
  have : 2 * C / k' = 2 * (C / k') := by ring
  rw [this]
  linarith

end w920300.w403676.v375591
