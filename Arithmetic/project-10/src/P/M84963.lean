module
public import P.M40494

public section

namespace w387988.w304991

open w351061

private theorem w275807 (A B : ℤ) :
    w326043 A B ≤ max (max (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)) (w160820 A B).natAbs :=
  le_max_of_le_left (max_le_max (Nat.le_mul_of_pos_left _ (by norm_num))
    (Nat.le_mul_of_pos_left _ (by norm_num)))

private theorem w221557 (A B : ℤ) :
    max (max (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)) (w160820 A B).natAbs ≤
      31 * w326043 A B := by
  have hA : A.natAbs ^ 3 ≤ w326043 A B := le_max_left _ _
  have hB : B.natAbs ^ 2 ≤ w326043 A B := le_max_right _ _
  have hD : (w160820 A B).natAbs ≤ 4 * A.natAbs ^ 3 + 27 * B.natAbs ^ 2 := by
    refine (Int.natAbs_add_le _ _).trans ?_
    simp [Int.natAbs_mul, Int.natAbs_pow]
  refine max_le (max_le ?_ ?_) ?_ <;> linarith

private theorem w789318 (A B : ℤ) :
    (A.natAbs * B.natAbs : ℝ) ≤ (w326043 A B : ℝ) ^ ((5 : ℝ) / 6) := by
  have hA : (A.natAbs : ℝ) ^ 3 ≤ w326043 A B := by exact_mod_cast le_max_left _ _
  have hB : (B.natAbs : ℝ) ^ 2 ≤ w326043 A B := by exact_mod_cast le_max_right _ _
  have w911673 : ((w326043 A B : ℝ) ^ ((5 : ℝ) / 6)) ^ 6 = (w326043 A B : ℝ) ^ 5 := by
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]
    norm_num
  refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by positivity) ?_
  calc (A.natAbs * B.natAbs : ℝ) ^ 6 = ((A.natAbs : ℝ) ^ 3) ^ 2 * ((B.natAbs : ℝ) ^ 2) ^ 3 := by
        ring
    _ ≤ (w326043 A B : ℝ) ^ 2 * (w326043 A B : ℝ) ^ 3 := by gcongr
    _ = _ := by rw [w911673]; ring

theorem w467612 : w527781 := by
  intro hT hR A B w418967 hA hB hD
  obtain ⟨-, -, -, hg, -⟩ := hT A B hA hB hD
  have w062432 := hR A B w418967 hA hB hD
  set c := (w884578 A B).1 + (w884578 A B).2
  have hH : w326043 A B ≤ c * w753557 A B := hg ▸ w275807 A B
  have w453817 : 0 < w753557 A B :=
    Nat.gcd_pos_of_pos_left _ (by positivity)
  refine ⟨?_, (Nat.le_mul_of_pos_right c w453817).trans (hg ▸ w221557 A B)⟩
  have w083233 : w856042 ((w884578 A B).1 * (w884578 A B).2 * c) * w756046 A B * w326043 A B ≤
      w452801 * w825106 A B * A.natAbs * B.natAbs * c := by
    refine (Nat.mul_le_mul_left _ hH).trans ?_
    rw [show ∀ x y z w : ℕ, x * y * (z * w) = x * w * y * z by intros; ring]
    exact Nat.mul_le_mul_right _ w062432
  have hpos : (0 : ℝ) < w326043 A B := by
    have : 0 < A.natAbs ^ 3 := by positivity
    exact_mod_cast this.trans_le (le_max_left _ _)
  rw [show -(1 : ℝ) / 6 = 5 / 6 - 1 by norm_num, Real.rpow_sub hpos, Real.rpow_one,
    ← mul_div_assoc, le_div_iff₀ hpos]
  calc _ ≤ (w452801 * w825106 A B * A.natAbs * B.natAbs * c : ℝ) := by
        exact_mod_cast w083233
    _ = w452801 * w825106 A B * c * (A.natAbs * B.natAbs : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (w789318 A B) (by positivity)

end w387988.w304991
