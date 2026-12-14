module
public import P.M18681

@[expose] public section

namespace w387988.v622112

open w351061 w387988 NumberField Real Module

theorem w659516 : w208810 := by
  intro w147444 w840653 w646797 w201916 w788521 w703397 w790653 A B w175775 hA hB F _ _ W p hΔ w624850 hp hlt
  by_contra w619423
  have hlt' : 1000 * B (60 * finrank ℚ F ^ 2) + A (finrank ℚ F) ^ 600 < p := hlt
  have w110546 : 1 ≤ finrank ℚ F := Module.finrank_pos
  have w592172 : finrank ℚ F ≤ finrank ℚ F ^ 7 := Nat.le_self_pow (by norm_num) _
  have w057948 := (hA (finrank ℚ F)).1
  have w143579 : 2 * finrank ℚ F < A (finrank ℚ F) := by
    have : 10 ^ 30 * finrank ℚ F ≤ 10 ^ 30 * finrank ℚ F ^ 7 := Nat.mul_le_mul_left _ w592172
    omega
  have w841855 : A (finrank ℚ F) ≤ A (finrank ℚ F) ^ 600 :=
    le_self_pow₀ (by omega) (by norm_num)
  have h5 : 5 ≤ p := by
    have : 10 ^ 30 * 1 ≤ 10 ^ 30 * finrank ℚ F ^ 7 :=
      Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ w110546)
    omega
  obtain ⟨K, _, _, V, hK, w418967⟩ :=
    w147444 B hB F W p hΔ w624850 hp h5 (by omega) (by omega) w619423
  exact w421437 w646797 w840653 w201916 w788521 w703397 w790653 w175775 hA hB V p (finrank ℚ F)
    w418967 hp hK hlt'

end w387988.v622112
