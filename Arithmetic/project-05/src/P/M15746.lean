module
public import Mathlib.Analysis.Polynomial.MahlerMeasure

@[expose] public section

noncomputable section

namespace w387988

open Polynomial

theorem w824009 {A B f : ℤ[X]} (hf : f ≠ 0) (hAB : A * B = f) {e H : ℕ} (he : f.natDegree ≤ e)
    (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) (i : ℕ) : |A.coeff i| ≤ ((2 ^ e * (e + 1) * H : ℕ) : ℤ) := by
  set v := Int.castRingHom ℂ
  have w573381 : Function.Injective v := Int.cast_injective
  have hA : A ≠ 0 := by rintro rfl; exact hf (by simp [← hAB])
  have hB : B ≠ 0 := by rintro rfl; exact hf (by simp [← hAB])
  have w332441 : 1 ≤ (B.map v).mahlerMeasure := by
    apply one_le_mahlerMeasure_of_one_le_norm_leadingCoeff
    rw [leadingCoeff_map_of_injective w573381]
    have : (1 : ℤ) ≤ |B.leadingCoeff| := Int.one_le_abs (leadingCoeff_ne_zero.mpr hB)
    simpa [v, Complex.norm_intCast] using (show (1 : ℝ) ≤ |(B.leadingCoeff : ℝ)| by exact_mod_cast this)
  have h1 := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i (A.map v) (B.map v) w332441
  rw [← Polynomial.map_mul, hAB, natDegree_map_eq_of_injective w573381, coeff_map] at h1
  have hM : (f.map v).mahlerMeasure ≤ ((e + 1) * H : ℕ) := by
    refine (mahlerMeasure_le_sum_norm_coeff _).trans ?_
    rw [Polynomial.sum_def, support_map_of_injective _ w573381]
    calc ∑ n ∈ f.support, ‖(f.map v).coeff n‖ ≤ ∑ _n ∈ f.support, (H : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [coeff_map]
          simpa [v, Complex.norm_intCast] using (show |(f.coeff n : ℝ)| ≤ H by exact_mod_cast hH n)
      _ ≤ ((e + 1) * H : ℕ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have : f.support.card ≤ e + 1 := f.card_supp_le_succ_natDegree.trans (by omega)
          push_cast
          gcongr
          exact_mod_cast this
  have w795580 : A.natDegree ≤ e := by
    have := natDegree_mul hA hB
    rw [hAB] at this
    omega
  have hch : (A.natDegree.choose i : ℝ) ≤ 2 ^ e := by
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) w795580)
  have h2 : ‖(v (A.coeff i))‖ ≤ 2 ^ e * (((e + 1) * H : ℕ) : ℝ) :=
    h1.trans (mul_le_mul hch hM (mahlerMeasure_nonneg _) (by positivity))
  have h3 : |(A.coeff i : ℝ)| ≤ ((2 ^ e * (e + 1) * H : ℕ) : ℝ) := by
    simpa [v, Complex.norm_intCast, mul_assoc] using h2
  exact_mod_cast h3

end w387988
