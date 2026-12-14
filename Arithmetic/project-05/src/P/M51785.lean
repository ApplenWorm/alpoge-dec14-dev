module
public import P.M17103
import P.M55729

@[expose] public section

namespace w439130.w859866.w451509

open Polynomial

namespace w660403

theorem w694509 {f : ℤ[X]} (hf : f ≠ 0) {H : ℕ} (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) :
    (1 : ℝ) ≤ H := by
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have h1 : (1 : ℤ) ≤ |f.leadingCoeff| := Int.one_le_abs hlc
  have h2 : (1 : ℤ) ≤ (H : ℤ) := h1.trans (hH f.natDegree)
  exact_mod_cast h2

theorem w444594 {c : ℤ} {H : ℕ} (w119855 : (1 : ℝ) ≤ H) (hc : |c| ≤ (H : ℤ)) :
    Real.log (max 1 |(c : ℝ)|) ≤ Real.log H := by
  have hcR : |(c : ℝ)| ≤ (H : ℝ) := by
    rw [← Int.cast_abs]; exact_mod_cast hc
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le w119855 hcR)

end w660403

open w660403 in
theorem w144070 : w660403 := by
  intro T hT f hsep hd H n hH a b hab w713276
  set d := f.natDegree
  have w029106 : f ≠ 0 := by
    rintro rfl
    simp [d] at hd
  have w119855 := w694509 w029106 hH
  have hδ : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hA : (0 : ℝ) ≤ (T (d + 1) n : ℝ) := Nat.cast_nonneg _
  have hF := hT (d + 1) n (by omega)
  have key := w439130.w859866.w958663 (n := d) hd hδ hA hF rfl hsep
    (B := Real.log H) (fun i => w444594 w119855 (hH i)) hab w713276
  set x : ℝ := ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * (T (d + 1) n : ℝ) * (1 + Real.log H)
  have h2 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1))
      = Real.exp x * (Real.exp (-x) * max |(a : ℝ)| |(b : ℝ)| ^ ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1))) := by
        rw [← mul_assoc, h2, one_mul]
    _ ≤ Real.exp x * (w351061.w856042 (b * w387988.w808530 f a b).natAbs : ℝ) :=
        mul_le_mul_of_nonneg_left key (Real.exp_pos _).le

end w439130.w859866.w451509
