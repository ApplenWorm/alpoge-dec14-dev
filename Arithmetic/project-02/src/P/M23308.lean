import P.M73269

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

namespace w228965

variable {κ : Type} [Field κ]

lemma w416154 : w324735.map (Int.castRingHom κ) =
    25 * X ^ 4 + 127 * X ^ 3 + 240 * X ^ 2 + 200 * X + 62 := by
  simp [w324735]

lemma w419079 : derivative (w324735.map (Int.castRingHom κ)) =
    100 * X ^ 3 + 381 * X ^ 2 + 480 * X + 200 := by
  rw [w416154]
  simp only [derivative_add, derivative_mul, derivative_X_pow, derivative_ofNat, derivative_X,
    Nat.cast_ofNat, C_ofNat]
  ring

lemma w794796 (w911673 : (6 : κ) ≠ 0) : IsCoprime (w324735.map (Int.castRingHom κ))
    (derivative (w324735.map (Int.castRingHom κ))) := by
  have h : C (6 : κ)⁻¹ * (6 : κ[X]) = 1 := by
    rw [← C_ofNat, ← C_mul, inv_mul_cancel₀ w911673, C_1]
  refine ⟨C (6 : κ)⁻¹ * (10000 * X ^ 2 + 25400 * X + 15613),
    C (6 : κ)⁻¹ * (-2500 * X ^ 3 - 9525 * X ^ 2 - 11871 * X - 4840), ?_⟩
  rw [w419079, w416154]
  linear_combination h

lemma w460746 {a b c : κ} (h : c ≠ 0) (e : c = a * b) : a ≠ 0 := by
  rintro rfl
  exact h (by rw [e, zero_mul])

lemma w589676 (r : ℕ) (hr : 0 < r) (h : (930 : κ) * r ≠ 0) :
    v407544 (2 * r - 1) ((w324735.map (Int.castRingHom κ)).comp (X ^ r)) := by
  have w276728 : (930 : κ) ≠ 0 := left_ne_zero_of_mul h
  have hr' : (r : κ) ≠ 0 := right_ne_zero_of_mul h
  have h2 : (2 : κ) ≠ 0 := w460746 (b := 465) w276728 (by norm_num)
  have h3 : (3 : κ) ≠ 0 := w460746 (b := 310) w276728 (by norm_num)
  have h5 : (5 : κ) ≠ 0 := w460746 (b := 186) w276728 (by norm_num)
  have h31 : (31 : κ) ≠ 0 := w460746 (b := 30) w276728 (by norm_num)
  have w911673 : (6 : κ) ≠ 0 := by
    rw [show (6 : κ) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  have w619322 : (62 : κ) ≠ 0 := by
    rw [show (62 : κ) = 2 * 31 by norm_num]; exact mul_ne_zero h2 h31
  have w429335 : (25 : κ) ≠ 0 := by
    rw [show (25 : κ) = 5 * 5 by norm_num]; exact mul_ne_zero h5 h5
  have w795580 : (w324735.map (Int.castRingHom κ)).natDegree = 4 := by
    rw [w416154]; compute_degree!
  have hlead : (w324735.map (Int.castRingHom κ)).leadingCoeff = 25 := by
    rw [leadingCoeff, w795580, w416154]
    simp [coeff_X_pow, coeff_X]
  refine ⟨h2, ?_, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := w794796 w911673
    rw [Separable, derivative_comp, derivative_X_pow]
    refine IsCoprime.mul_right (IsCoprime.mul_right ?_ ?_) ?_
    · exact ⟨0, C (r : κ)⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hr', C_1]⟩
    · refine IsCoprime.pow_right (IsCoprime.symm ?_)
      refine (irreducible_X.coprime_iff_not_dvd).mpr ?_
      rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_comp, eval_pow, eval_X, zero_pow hr.ne',
        w416154]
      simpa using w619322
    · exact ⟨a.comp (X ^ r), b.comp (X ^ r), by
        rw [← mul_comp, ← mul_comp, ← add_comp, hab, one_comp]⟩
  · rw [natDegree_comp, w795580, natDegree_X_pow]; omega
  · rw [leadingCoeff_comp (by rw [natDegree_X_pow]; omega), hlead, leadingCoeff_X_pow, one_pow,
      mul_one]
    exact ⟨5, by norm_num⟩

end w228965

theorem w228965 : v665085 := by
  refine ⟨fun κ _ h => ?_, fun r hr κ _ h => ?_⟩
  · have w911673 : (6 : κ) ≠ 0 := by exact_mod_cast h
    have h2 : (2 : κ) ≠ 0 := w228965.w460746 (b := 3) w911673 (by norm_num)
    have hm : (X ^ 6 - 2 : ℤ[X]).map  (Int.castRingHom κ) = X ^ 6 - C 2 := by
      rw [C_ofNat]; simp
    refine ⟨h2, ?_, ?_, ?_⟩
    · rw [hm]; exact separable_X_pow_sub_C 2 (by exact_mod_cast w911673) h2
    · rw [hm]; compute_degree!
    · rw [hm, leadingCoeff_X_pow_sub_C (by norm_num)]; exact ⟨1, by ring⟩
  · rw [Polynomial.map_comp, Polynomial.map_pow, map_X]
    exact w228965.w589676 r hr (by exact_mod_cast h)

end w439130.w705092.w113691
