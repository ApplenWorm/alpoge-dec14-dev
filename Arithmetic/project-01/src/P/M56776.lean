module
public import P.M22359

public section

namespace w387988

open w351061 Real

private lemma w591618 (n : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, (n.factorization p + 1) = n.divisors.card :=
  (Nat.card_divisors hn).symm

private lemma w015303 {C N : ℝ} (hC : 1 ≤ C) (hN : 0 ≤ N) (m : ℕ) :
    (C * N ^ (7 : ℝ)) ^ (1 / ((7 * m + 7 : ℕ) : ℝ)) ≤ C * N ^ (1 / ((m : ℝ) + 1)) := by
  have hk : (0 : ℝ) < ((7 * m + 7 : ℕ) : ℝ) := by positivity
  have w743545 : 0 ≤ N ^ (7 : ℝ) := rpow_nonneg hN _
  rw [mul_rpow (by linarith) w743545, ← rpow_mul hN]
  have he : (7 : ℝ) * (1 / ((7 * m + 7 : ℕ) : ℝ)) = 1 / ((m : ℝ) + 1) := by
    push_cast
    field_simp
  rw [he]
  gcongr
  calc C ^ (1 / ((7 * m + 7 : ℕ) : ℝ)) ≤ C ^ (1 : ℝ) := by
        apply rpow_le_rpow_of_exponent_le hC
        rw [div_le_one hk]
        exact_mod_cast (by omega : 1 ≤ 7 * m + 7)
    _ = C := rpow_one C

theorem w681026 : w713635 := by
  intro hD w319278 K hK m W hΔ w159613
  set D := W.Δ.natAbs with w134855
  have hD0 : D ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  rw [w591618 D hD0]
  set N : ℝ := (w445573 W : ℝ) with w902749
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set G : ℝ := (w746527 K 0 : ℝ) with w281082
  have hG : 1 ≤ G := by
    simp only [w281082, w746527]
    have : 1 ≤ 6 ^ 12 * 36 ^ 7 * max (K (w865801 0)) 1 ^ 7 :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact_mod_cast this
  have w712974 := w319278 K hK 0 W hΔ w159613
  have h7 : (6 : ℝ) + 1 / (((0 : ℕ) : ℝ) + 1) = 7 := by norm_num
  rw [h7] at w712974
  have w348618 : (D : ℝ) ≤ G * N ^ (7 : ℝ) := by
    refine le_trans ?_ w712974
    have habs : (D : ℝ) = ((|W.Δ| : ℤ) : ℝ) := by
      rw [w134855, Nat.cast_natAbs]
    rw [habs]
    exact_mod_cast le_max_right _ _
  have hcard := hD (7 * m + 7) D (by omega)
  have w432456 : (D : ℝ) ^ (1 / ((7 * m + 7 : ℕ) : ℝ)) ≤ G * N ^ (1 / ((m : ℝ) + 1)) :=
    le_trans (rpow_le_rpow (Nat.cast_nonneg _) w348618 (by positivity))
      (w015303 hG hN m)
  have hconst : (w896192 K m : ℝ) =
      ((2 * (7 * m + 7)) ^ 2 ^ (7 * m + 7) : ℕ) * G := by
    simp only [w896192, w281082]
    rw [show 14 * m + 14 = 2 * (7 * m + 7) by ring]
    push_cast
    ring
  rw [hconst, mul_assoc]
  calc (D.divisors.card : ℝ)
      ≤ ((2 * (7 * m + 7)) ^ 2 ^ (7 * m + 7) : ℕ) * (D : ℝ) ^ (1 / ((7 * m + 7 : ℕ) : ℝ)) :=
        hcard
    _ ≤ ((2 * (7 * m + 7)) ^ 2 ^ (7 * m + 7) : ℕ) * (G * N ^ (1 / ((m : ℝ) + 1))) := by
        gcongr

end w387988
