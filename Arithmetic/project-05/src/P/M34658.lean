module
public import P.M17103

@[expose] public section

namespace w439130.w859866.w451509
open Polynomial w439130.w409989.w451509

theorem w541840 (hE : w660403) (hL : w136541) (hP : w329392) :
    w853421 := by
  intro T hT f hsep H n hH a b hab w713276
  have w062432 : (0 : ℝ) ≤ (w351061.w856042 (b * w387988.w808530 f a b).natAbs : ℝ) := Nat.cast_nonneg _
  rcases le_or_gt f.natDegree 1 with hd | hd
  · have hK : (1 : ℝ) ≤ (w218176 T f.natDegree H n : ℝ) := by
      unfold w218176
      exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
    calc max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1))
        ≤ (w351061.w856042 (b * w387988.w808530 f a b).natAbs : ℝ) := hL f hd n a b w713276
      _ ≤ (w218176 T f.natDegree H n : ℝ) *
            (w351061.w856042 (b * w387988.w808530 f a b).natAbs : ℝ) := le_mul_of_one_le_left w062432 hK
  · calc max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1))
        ≤ Real.exp (((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * T (f.natDegree + 1) n * (1 + Real.log H)) *
            (w351061.w856042 (b * w387988.w808530 f a b).natAbs : ℝ) := hE T hT f hsep hd H n hH a b hab w713276
      _ ≤ (w218176 T f.natDegree H n : ℝ) *
            (w351061.w856042 (b * w387988.w808530 f a b).natAbs : ℝ) :=
        mul_le_mul_of_nonneg_right (hP f.natDegree H (T (f.natDegree + 1) n) n) w062432

end w439130.w859866.w451509
