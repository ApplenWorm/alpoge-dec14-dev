module
public import P.M29757

@[expose] public section

namespace w387988

open w351061

private lemma w047170 {c F r : ℝ} (hc : 0 < c) (hF : 0 < F)
    (w800715 : c * F ^ (1 - (1 / 4) : ℝ) ≤ r) (w974735 : r ^ 2 ≤ F) : F ≤ c⁻¹ ^ 4 := by
  set x : ℝ := F ^ (1 / 4 : ℝ) with w099048
  have hx : 0 < x := Real.rpow_pos_of_pos hF _
  have w501123 : x ^ 4 = F := by
    rw [w099048, ← Real.rpow_natCast, ← Real.rpow_mul hF.le]; norm_num
  have hx3 : F ^ (1 - (1 / 4) : ℝ) = x ^ 3 := by
    rw [w099048, ← Real.rpow_natCast, ← Real.rpow_mul hF.le]; norm_num
  rw [hx3] at w800715
  have hsq : (c * x ^ 3) ^ 2 ≤ x ^ 4 :=
    (pow_le_pow_left₀ (by positivity) w800715 2).trans (w501123 ▸ w974735)
  have w227713 : (c * x) ^ 2 * x ^ 4 ≤ 1 * x ^ 4 := by
    linarith [show (c * x ^ 3) ^ 2 = (c * x) ^ 2 * x ^ 4 by ring]
  have hcx : c * x ≤ 1 := by nlinarith [le_of_mul_le_mul_right w227713 (pow_pos hx 4), mul_pos hc hx]
  have hxc : x ≤ c⁻¹ := by rw [← one_div, le_div_iff₀ hc]; linarith
  rw [← w501123]
  exact pow_le_pow_left₀ hx.le hxc 4

theorem w484940 : w971463 := by
  intro w491845 w062432
  obtain ⟨c, hc, hb⟩ := w062432 (1 / 4) (by norm_num)
  refine (Set.finite_Iic (⌈c⁻¹ ^ 4⌉₊ + 1)).subset fun n hn => ?_
  have hpos : 0 < Nat.fib n := hn.1
  have hn1 : 1 ≤ n := Nat.fib_pos.mp hpos
  have w974735 : w856042 (Nat.fib n) ^ 2 ≤ Nat.fib n := w491845 2 _ hn
  have hle := w047170 hc (by exact_mod_cast hpos) (hb n hn1)
    (by exact_mod_cast w974735)
  have hceil : Nat.fib n ≤ ⌈c⁻¹ ^ 4⌉₊ := by exact_mod_cast hle.trans (Nat.le_ceil _)
  have := Nat.le_fib_add_one n
  simp only [Set.mem_Iic]
  omega

end w387988
