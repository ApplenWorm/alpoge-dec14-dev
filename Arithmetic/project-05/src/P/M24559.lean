module
public import P.M17103

@[expose] public section

namespace w439130.w859866.w451509
open Polynomial w439130.w409989.w451509

theorem w347511 (hE : w660403) (hL : w136541) (hM : w786600) :
    w598404 := by
  intro T hT q n f hsep hq H w775326 hH a b hab w713276
  subst hq
  have w062432 : (0 : ℝ) ≤ (w351061.w856042 (b * w387988.w808530 f a b).natAbs : ℝ) := Nat.cast_nonneg _
  unfold w430385
  rcases le_or_gt f.natDegree 1 with hd | hd
  · have w313712 : (1 : ℝ) ≤ (H : ℝ) ^ (3 * f.natDegree * T (f.natDegree + 1) n) :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ H))
    calc _ ≤ (w351061.w856042 (b * w387988.w808530 f a b).natAbs : ℝ) := hL f hd n a b w713276
      _ = 1 * (w351061.w856042 (b * w387988.w808530 f a b).natAbs : ℝ) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right w313712 w062432
  · calc _ ≤ _ := hE T hT f hsep hd H n hH a b hab w713276
      _ ≤ _ := mul_le_mul_of_nonneg_right (hM f.natDegree H (T (f.natDegree + 1) n) n w775326) w062432

end w439130.w859866.w451509
