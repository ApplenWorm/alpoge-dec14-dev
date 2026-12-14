import P.M51623
import P.M65979
import P.M28223

namespace w439130.v850939.v611333

open w351061 NumberField Module IntermediateField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

theorem w562626 (x : F) : w733392.v818239 x = ht x := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have h := w387988.w428660 (L := F) (AdjoinSimple.gen ℚ x)
  rw [AdjoinSimple.algebraMap_gen] at h
  rw [h, w733392.v818239, absLogHeight₁, absMulHeight₁, dite_eq_left hx, Real.log_rpow (Height.mulHeight₁_pos _), ht,
    Height.logHeight₁_eq_log_mulHeight₁, div_eq_inv_mul]

theorem w607405 (x : F) : w733392.w475315 F x = w647290 x := by
  unfold w733392.w475315 w733392.w351889 w647290
  rw [Real.log_finprod fun v => ?_]
  · congr 1
    refine finsum_congr fun v => ?_
    rw [finsum_eq_if, Valuation.map_sub_swap]
    split_ifs <;> simp
  · split_ifs
    · exact Nat.cast_pos.2 (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
    · exact one_pos

def w822206 (D : ℕ) : ℕ := 2 ^ 2 ^ (5000 * 2 ^ D)

theorem w295189 (D : ℕ) : 2 ≤ w822206 D := Nat.le_self_pow (Nat.two_pow_pos _).ne' 2

theorem w285415 {D : ℕ} (hF : finrank ℚ F ≤ D) (t : F) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    w733392.v818239 t ≤ w822206 D * (finrank ℚ F : ℝ) ^ 1 * (1 + w733392.w475315 F t + w733392.w280798 F) := by
  have h : w588642 (finrank ℚ F) (1 / (((0 : ℕ) : ℝ) + 1)) (2 ^ 2 ^ (2500 * 2 ^ finrank ℚ F * (0 + 2)) : ℕ) :=
    w439130.w230949 _ 0
  have hle : 2 ^ 2 ^ (2500 * 2 ^ finrank ℚ F * (0 + 2)) ≤ w822206 D := by
    have := Nat.pow_le_pow_right two_pos hF
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  have H := (h F rfl t h0 h1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hle) (by linarith)))
  have hA : (2 : ℝ) ≤ w822206 D := by exact_mod_cast w295189 D
  have hd : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have hN : 0 ≤ w647290 t := div_nonneg
    (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hrd : (finrank ℚ F : ℝ) * w733392.w280798 F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ (by positivity)
  rw [w562626, w607405, pow_one, mul_assoc, mul_add, hrd]
  rw [show (1 + 1 / (((0 : ℕ) : ℝ) + 1)) = 2 by norm_num] at H
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ 1 + w647290 t))
    (by linarith : (0 : ℝ) ≤ w822206 D)
  have h4 := mul_le_mul_of_nonneg_right hA hN
  linarith

end w439130.v850939.v611333
