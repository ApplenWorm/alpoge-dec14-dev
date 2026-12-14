module

public import P.M40494

@[expose] public section

namespace w387988.w304991

private theorem w754367 {u v : ℤ} (hu : u ≠ 0) (w573381 : 0 < v) (hw : u + v ≠ 0)
    (huv : IsCoprime u v) {p : ℕ × ℕ}
    (hp : p = if 0 < u then (u.natAbs, v.natAbs)
      else if 0 < u + v then ((u + v).natAbs, u.natAbs) else (v.natAbs, (u + v).natAbs)) :
    0 < p.1 ∧ 0 < p.2 ∧ p.1.Coprime p.2 ∧
      ((p.1 : ℤ) + p.2) = max (max |u| v) |u + v| ∧
      (p.1 : ℤ) * p.2 * (p.1 + p.2) = |u| * v * |u + v| := by
  obtain ⟨a, b, hab⟩ := huv
  split_ifs at hp with h₁ h₂ <;> subst hp
  · refine ⟨by omega, by omega, Int.isCoprime_iff_gcd_eq_one.mp ⟨a, b, hab⟩, ?_, ?_⟩ <;>
      simp only [Int.natCast_natAbs, abs_of_pos h₁, abs_of_pos w573381,
        abs_of_pos (by omega : 0 < u + v)]
    omega
  · refine ⟨by omega, by omega,
      Int.isCoprime_iff_gcd_eq_one.mp ⟨b, a - b, by linear_combination hab⟩, ?_, ?_⟩ <;>
      simp only [Int.natCast_natAbs, abs_of_neg (by omega : u < 0), abs_of_pos h₂]
    · omega
    · ring
  · refine ⟨by omega, by omega,
      Int.isCoprime_iff_gcd_eq_one.mp ⟨b - a, a, by linear_combination hab⟩, ?_, ?_⟩ <;>
      simp only [Int.natCast_natAbs, abs_of_neg (by omega : u < 0), abs_of_pos w573381,
        abs_of_neg (by omega : u + v < 0)]
    · omega
    · ring

theorem w238775 : w709514 := by
  intro A B hA hB hD
  have h4 : (4 * A ^ 3).natAbs = 4 * A.natAbs ^ 3 := by simp [Int.natAbs_mul, Int.natAbs_pow]
  have w353514 : (27 * B ^ 2).natAbs = 27 * B.natAbs ^ 2 := by simp [Int.natAbs_mul, Int.natAbs_pow]
  have hg : 0 < w753557 A B := Nat.gcd_pos_of_pos_left _ (by positivity)
  have w101753 : (0 : ℤ) < w753557 A B := by exact_mod_cast hg
  have w143579 : (w753557 A B : ℤ) ∣ 4 * A ^ 3 := Int.natCast_dvd.mpr (h4 ▸ Nat.gcd_dvd_left _ _)
  have w600512 : (w753557 A B : ℤ) ∣ 27 * B ^ 2 := Int.natCast_dvd.mpr (w353514 ▸ Nat.gcd_dvd_right _ _)
  have hu : w669077 A B * w753557 A B = 4 * A ^ 3 := Int.ediv_mul_cancel w143579
  have w573381 : w802660 A B * w753557 A B = 27 * B ^ 2 := Int.ediv_mul_cancel w600512
  have hw : (w669077 A B + w802660 A B) * w753557 A B = w160820 A B := by
    rw [add_mul, hu, w573381, w160820]
  have hcop : IsCoprime (w669077 A B) (w802660 A B) := by
    rw [Int.isCoprime_iff_gcd_eq_one, w669077, w802660, Int.gcd_div w143579 w600512, Int.gcd, h4, w353514,
      Int.natAbs_natCast]
    exact Nat.div_self hg
  have w347809 : 0 < B ^ 2 := lt_of_le_of_ne (sq_nonneg B) (pow_ne_zero 2 hB).symm
  have w598398 : 0 < w802660 A B := by nlinarith
  have hu0 : w669077 A B ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hu
    exact hA (by simpa using hu.symm)
  have hw0 : w669077 A B + w802660 A B ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hw
    exact hD hw.symm
  obtain ⟨ha, hb, hab, hsum, w728137⟩ := w754367 (p := w884578 A B) hu0 w598398 hw0 hcop rfl
  have w012213 : |w669077 A B| * w753557 A B = 4 * |A| ^ 3 := by
    rw [← abs_of_pos w101753, ← abs_mul, hu, abs_mul, abs_pow]
    norm_num
  have ev : w802660 A B * w753557 A B = 27 * |B| ^ 2 := by rw [w573381, sq_abs]
  have w784294 : |w669077 A B + w802660 A B| * w753557 A B = |w160820 A B| := by
    rw [← abs_of_pos w101753, ← abs_mul, hw]
  refine ⟨ha, hb, hab, ?_, ?_⟩ <;> rw [← Nat.cast_inj (R := ℤ)] <;> push_cast
  · rw [hsum, max_mul_of_nonneg _ _ w101753.le, max_mul_of_nonneg _ _ w101753.le, w012213, ev, w784294]
  · calc _ = (|w669077 A B| * w753557 A B) * (w802660 A B * w753557 A B) *
          (|w669077 A B + w802660 A B| * w753557 A B) := by rw [w728137]; ring
      _ = _ := by rw [w012213, ev, w784294]

end w387988.w304991
