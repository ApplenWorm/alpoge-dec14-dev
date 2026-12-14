import P.M37230

noncomputable section
namespace w439130.w000119
open MvPolynomial NumberField Module w439130.v896959 w439130.F

namespace w081109

theorem w421693 (F : Type) [Field F] [NumberField F] : 1 ≤ w627752 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have := Real.log_nonneg h
  unfold w627752
  linarith

theorem w904731 (d q r : ℕ) (hd : 1 ≤ d) :
    3 * q * (d + q + 1) + 3 * q + r * d + 1 ≤ w316249 d q r := by
  have h1 : 3 * q * (d + q + 1) + 3 * q + 1 ≤ 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 := by
    have hq : q + 1 ≤ (q + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have hn : d + q + 2 ≤ (d + q + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
    have : (q + 1) * (d + q + 2) ≤ (q + 1) ^ 3 * (d + q + 2) ^ 2 := Nat.mul_le_mul hq hn
    nlinarith
  have h2 : r * d ≤ 100 * d * (r + 1) ^ 4 := by
    have : r ≤ (r + 1) ^ 4 := le_trans (Nat.le_succ r) (Nat.le_self_pow (by norm_num) _)
    nlinarith
  unfold w316249
  omega

theorem w266498 (d q r : ℕ) (hd : 1 ≤ d) (L B : ℝ) (hL : 1 ≤ L) (hB : 0 ≤ B) :
    B + q * Real.log (2 * (d + q + 1)) + 2 * Real.log (q + 1) + q * (L + Real.log (d + q + 1)) + r * d * L ≤
      w316249 d q r * (L + B) := by
  have hn : (0 : ℝ) < d + q + 1 := by positivity
  have l1 : Real.log (2 * (d + q + 1)) ≤ 2 * (d + q + 1) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (d + q + 1)); linarith
  have w079641 : Real.log (d + q + 1) ≤ d + q + 1 := by
    have := Real.log_le_sub_one_of_pos hn; linarith
  have w166225 : Real.log (q + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < q + 1); linarith
  have hN : ((3 * q * (d + q + 1) + 3 * q + r * d + 1 : ℕ) : ℝ) ≤ w316249 d q r := by
    exact_mod_cast w904731 d q r hd
  push_cast at hN
  have hq : (0 : ℝ) ≤ q := by positivity
  have hr : (0 : ℝ) ≤ r := by positivity
  have w223204 : (0 : ℝ) ≤ d := by positivity
  have e1 : q * Real.log (2 * (d + q + 1)) ≤ q * (2 * (d + q + 1)) := mul_le_mul_of_nonneg_left l1 hq
  have e2 : q * Real.log (d + q + 1) ≤ q * (d + q + 1) := mul_le_mul_of_nonneg_left w079641 hq
  have w694113 : (3 * q * (d + q + 1) + 3 * q : ℝ) ≤ (3 * q * (d + q + 1) + 3 * q) * L := by
    have : (0 : ℝ) ≤ 3 * q * (d + q + 1) + 3 * q := by positivity
    nlinarith
  have hP : (0 : ℝ) ≤ 3 * q * (d + q + 1) + 3 * q + r * d := by positivity
  have w033666 : (1 : ℝ) * B ≤ w316249 d q r * B := by
    apply mul_le_mul_of_nonneg_right _ hB; linarith
  have w574061 : (3 * q * (d + q + 1) + 3 * q + r * d : ℝ) * L ≤ w316249 d q r * L := by
    apply mul_le_mul_of_nonneg_right _ (by linarith); linarith
  nlinarith

end w081109

open w081109 in
theorem w116895 : w081109 := by
  intro w269187 w928473 F _ _ q r G B a b R hq hr hB hR _
  have w110546 : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast w110546
  have hL := w421693 F
  have hy := hR.w582849
  obtain ⟨w595136, w729679⟩ := (w928473 F (R.v080867 G) 0).2.2.2.2.2.1 hy
  have w203211 : 0 ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ finrank ℚ F := by positivity
    have : (0 : ℝ) ≤ q := by positivity
    linarith)
  have w142431 : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ q := by positivity
    linarith)
  have w555781 : 0 ≤ Real.log ((finrank ℚ F : ℝ) + q + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ finrank ℚ F := by positivity
    have : (0 : ℝ) ≤ q := by positivity
    linarith)
  have hB' : 0 ≤ B + q * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) + Real.log (q + 1) := by positivity
  have w107972 := w269187 F q (R.v489398 G) _ R.num R.den hR.w475112 hB' hR.coeff
  have hmax : max (w168457 R.num) (w168457 R.den) ≤
      w351061.ht ((a : F) / b) + w627752 F + Real.log ((finrank ℚ F : ℝ) + q + 1) :=
    max_le hR.w391816 (by linarith [hR.w269857])
  have w985840 : (0 : ℝ) ≤ q := by positivity
  have w237824 : w168457 (R.v080867 G) ≤ q * w351061.ht ((a : F) / b) +
      (B + q * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) + 2 * Real.log (q + 1) +
        q * (w627752 F + Real.log ((finrank ℚ F : ℝ) + q + 1))) := by
    have := mul_le_mul_of_nonneg_left hmax w985840
    have w573381 : w168457 (R.v080867 G) ≤ _ := w107972
    nlinarith
  have w032394 := w266498 (finrank ℚ F) q r w110546 (w627752 F) B hL hB
  have hA : w370835 (R.v080867 G) / finrank ℚ F ≤ w168457 (R.v080867 G) := by
    rw [div_le_iff₀ hd]; linarith
  have w967578 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have w878237 : (r : ℝ) * w627752 F ≤ r * finrank ℚ F * w627752 F := by
    have : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast w110546
    have : (0 : ℝ) ≤ r * w627752 F := by positivity
    nlinarith
  have hpos : 0 ≤ B + q * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) + 2 * Real.log (q + 1) +
      q * (w627752 F + Real.log ((finrank ℚ F : ℝ) + q + 1)) := by
    have : 0 ≤ w627752 F := by linarith
    positivity
  have w371839 : (0 : ℝ) ≤ r * finrank ℚ F * w627752 F := by
    have : 0 ≤ w627752 F := by linarith
    positivity
  refine ⟨div_nonneg w595136 hd.le, by linarith, ?_, ?_⟩
  · calc w168457 R.beta
        ≤ (w168457 (R.v080867 G) - w370835 (R.v080867 G) / finrank ℚ F) / r + finrank ℚ F * w627752 F := hR.w663912
      _ = (w168457 (R.v080867 G) - w370835 (R.v080867 G) / finrank ℚ F + r * (finrank ℚ F * w627752 F)) / r := by
        rw [add_div _ (r * _ : ℝ), mul_div_cancel_left₀ _ w967578.ne']
      _ ≤ _ := (div_le_div_iff_of_pos_right w967578).mpr (by linarith)
  · linarith [hR.w241354]

end w439130.w000119
