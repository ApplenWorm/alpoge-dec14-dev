module

public import P.M26907

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w413812

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {w231743 : w177254 L β₀ A a c B} {K₀ Q cH w908345 w402844 w066321 : ℕ}

theorem w843734 (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321) (hx : 1 ≤ w231743.x) (b : Fin w231743.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    ∑ k : {k : R.w558414 // R.w600635 k = b}, R.S k.1 τ u = R.w514909 b τ u := by
  classical
  have hx0 : 0 < w231743.x := by linarith
  have hη : 0 < w231743.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) w231743.w835297
  have w273365 : w231743.x ^ (-6 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  have w029106 : 0 < R.w253013 := by
    unfold w497097.w253013
    exact div_pos hη (by exact_mod_cast R.w309291)
  have hf1 : R.w253013 ≤ 1 / 10 := by
    unfold w497097.w253013
    have := R.w020665
    have h1 : w231743.η * w231743.x ^ (-6 : ℝ) ≤ w231743.η := mul_le_of_le_one_right hη.le w273365
    linarith [w231743.w551512]
  have hL : 0 ≤ R.w388437 := by
    unfold w497097.w388437
    exact Real.log_nonneg (by exact_mod_cast R.w639599.one_lt.le)
  rw [← Finset.sum_subtype (Finset.univ.filter fun k => R.w600635 k = b) (fun k => by simp)
    (fun k => R.S k τ u)]
  simp only [w497097.w514909, Pi.add_apply]
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  congr 1
  · unfold w177254.w664428 w738418
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases h : w231743.w683382 ν = b <;> simp [h, w497097.w600635, w497097.S]
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b (fun b' _ hb' => Finset.sum_eq_zero fun j _ => by simp [w497097.w600635, hb'])
      (by simp)]
    simp only [w497097.w600635, w497097.S, ↓reduceIte]
    rw [Fin.sum_univ_eq_sum_range (fun i => w383082 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 b) i τ u) R.v958648]
    exact w771981 w029106 hf1 hL τ u

end w920300.w413812
