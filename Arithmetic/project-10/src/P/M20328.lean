module
public import P.M40494

@[expose] public section

namespace w387988.w304991

private lemma w306957 (A B : ℤ) : (w160820 A B).natAbs ≤ 31 * w326043 A B := by
  have hA : A.natAbs ^ 3 ≤ w326043 A B := le_max_left _ _
  have hB : B.natAbs ^ 2 ≤ w326043 A B := le_max_right _ _
  calc (w160820 A B).natAbs ≤ (4 * A ^ 3).natAbs + (27 * B ^ 2).natAbs := Int.natAbs_add_le _ _
    _ = 4 * A.natAbs ^ 3 + 27 * B.natAbs ^ 2 := by simp [Int.natAbs_mul, Int.natAbs_pow]
    _ ≤ 31 * w326043 A B := by omega

private lemma w670958 (p q : ℤ) (hq : q ≠ 0) :
    max ((p : ℚ) / q).num.natAbs ((p : ℚ) / q).den ≤ max p.natAbs q.natAbs := by
  rw [← Rat.divInt_eq_div]
  refine max_le_max ?_ ?_
  · rcases eq_or_ne p 0 with rfl | hp
    · simp
    · exact Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd p hq) hp
  · have := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd p q)
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hq) (by simpa using this)

theorem w973869 : w322635 := by
  intro A B hD
  have hA : A.natAbs ^ 3 ≤ w326043 A B := le_max_left _ _
  have hnum : (6912 * A ^ 3).natAbs = 6912 * A.natAbs ^ 3 := by
    simp [Int.natAbs_mul, Int.natAbs_pow]
  refine (w670958 _ _ hD).trans (max_le ?_ ?_)
  · omega
  · have := w306957 A B
    omega

end w387988.w304991
