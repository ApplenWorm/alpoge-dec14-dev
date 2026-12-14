module
public import P.M82168

@[expose] public section

namespace w387988.w902596

open w351061 Polynomial
open scoped Nat

private lemma w598401 {b d M k j : ℕ} (hb : b ≤ d + 1)
    (hM : 1 ≤ M) (hk : k ≤ d + 1) (hj : j ≤ d + 1) :
    2 * (b ^ k * M ^ j) ≤ w379068 d M := by
  rw [w379068, mul_pow]
  exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul
    ((Nat.pow_le_pow_left hb k).trans (Nat.pow_le_pow_right (by omega) hk))
    (Nat.pow_le_pow_right hM hj))

private lemma w998234 {e n : ℕ} {K L Z r C F : ℝ} (hK : 0 ≤ K) (hL : 2 ≤ L)
    (w512847 : 1 ≤ Z) (hr₀ : 0 ≤ r) (hr : r ≤ L * Z ^ e) (hC₁ : 1 ≤ C) (hC : C ≤ L)
    (hF₀ : 0 ≤ F) (hF : C * F ≤ Z ^ (e + 2) + r)
    (hB : Z ^ (e + 2) ≤ K * (Z * r * C * 4 ^ n) ^ (1 + 1 / (((2 * e + 3 : ℕ) : ℝ) + 1))) :
    F ≤ (K ^ 2 * L ^ 9) ^ (e + 2) * ((256 : ℝ) ^ (e + 2)) ^ n := by
  have w901225 : 0 < Z := one_pos.trans_le w512847
  have w640087 : 0 ≤ Z * r * C * 4 ^ n := by positivity
  have hX : Z * r * C * 4 ^ n ≤ Z ^ (e + 1) * (L ^ 2 * 4 ^ n) :=
    calc Z * r * C * 4 ^ n ≤ Z * (L * Z ^ e) * L * 4 ^ n := by gcongr
      _ = Z ^ (e + 1) * (L ^ 2 * 4 ^ n) := by ring
  have w462571 : ((Z * r * C * 4 ^ n) ^ (1 + 1 / (((2 * e + 3 : ℕ) : ℝ) + 1))) ^ (2 * (e + 2)) =
      (Z * r * C * 4 ^ n) ^ (2 * e + 5) := by
    rw [← Real.rpow_mul_natCast w640087, ← Real.rpow_natCast _ (2 * e + 5)]
    congr 1
    push_cast
    field_simp
    ring
  have h₁ := pow_le_pow_left₀ (by positivity) hB (2 * (e + 2))
  rw [mul_pow, w462571] at h₁
  have h₂ : Z ^ ((e + 1) * (2 * e + 5)) * Z ^ (e + 3) ≤
      Z ^ ((e + 1) * (2 * e + 5)) * (K ^ (2 * (e + 2)) * (L ^ 2 * 4 ^ n) ^ (2 * e + 5)) :=
    calc Z ^ ((e + 1) * (2 * e + 5)) * Z ^ (e + 3) = (Z ^ (e + 2)) ^ (2 * (e + 2)) := by ring
      _ ≤ K ^ (2 * (e + 2)) * (Z * r * C * 4 ^ n) ^ (2 * e + 5) := h₁
      _ ≤ K ^ (2 * (e + 2)) * (Z ^ (e + 1) * (L ^ 2 * 4 ^ n)) ^ (2 * e + 5) := by gcongr
      _ = _ := by ring
  have w675658 : Z ^ (e + 2) ≤ K ^ (2 * (e + 2)) * (L ^ 2 * 4 ^ n) ^ (2 * e + 5) :=
    (pow_le_pow_right₀ w512847 (Nat.le_succ _)).trans (le_of_mul_le_mul_left h₂ (by positivity))
  have w886162 : Z ^ e ≤ Z ^ (e + 2) := pow_le_pow_right₀ w512847 (by omega)
  calc F ≤ C * F := le_mul_of_one_le_left hF₀ hC₁
    _ ≤ Z ^ (e + 2) + L * Z ^ (e + 2) := hF.trans (by gcongr; exact hr.trans (by gcongr))
    _ ≤ L ^ 2 * Z ^ (e + 2) := by
      have := mul_le_mul_of_nonneg_right (show 1 + L ≤ L ^ 2 by nlinarith) (pow_pos w901225 (e + 2)).le
      linarith
    _ ≤ L ^ 2 * (K ^ (2 * (e + 2)) * (L ^ 2 * 4 ^ n) ^ (2 * e + 5)) := by gcongr
    _ = K ^ (2 * (e + 2)) * L ^ (4 * e + 12) * 4 ^ (n * (2 * e + 5)) := by ring
    _ ≤ K ^ (2 * (e + 2)) * L ^ (9 * e + 18) * 4 ^ (n * (4 * e + 8)) := by
      gcongr <;> linarith
    _ = (K ^ 2 * L ^ 9) ^ (e + 2) * ((256 : ℝ) ^ (e + 2)) ^ n := by
      rw [← pow_mul, show (256 : ℝ) = 4 ^ 4 by norm_num, ← pow_mul]
      ring

theorem w263634 : w556820 := by
  intro hG hD hV e K hK P M hP hM x n hx
  obtain ⟨w107972, w379370⟩ := hV P M (by omega) hM x
  rw [hP] at w107972
  rw [hx, abs_of_nonneg (by positivity : (0 : ℤ) ≤ n !)] at w107972 w379370
  refine ⟨?_, w379370⟩
  have ha : P.coeff (e + 2) ≠ 0 := by
    rw [← hP, coeff_natDegree, Ne, leadingCoeff_eq_zero]
    rintro rfl
    simp at hP
  have haM : |P.coeff (e + 2)| ≤ M := hM _
  have hM₁ : 1 ≤ M := by exact_mod_cast (Int.one_le_abs ha).trans haM
  obtain ⟨L, hL⟩ : ∃ L, L = w379068 (e + 2) M := ⟨_, rfl⟩
  suffices n ≤ L ∨ n ≤ 3 * 256 ^ (e + 2) + Nat.log 2 ((K ^ 2 * L ^ 9) ^ (e + 2)) by
    rw [w334092, ← hL]
    omega
  by_cases w755455 : |x| ≤ M
  · left
    have h₁ : (n ! : ℤ) ≤ ((e + 3) ^ 1 * M ^ (e + 3) : ℕ) :=
      calc (n ! : ℤ) ≤ (↑(e + 2) + 1) * M * max 1 |x| ^ (e + 2) := w107972
        _ ≤ (↑(e + 2) + 1) * M * M ^ (e + 2) := by
          gcongr
          exact max_le (by exact_mod_cast hM₁) w755455
        _ = _ := by push_cast; ring
    have h₂ := w598401 (b := e + 3) (d := e + 2) (k := 1)
      (j := e + 3) le_rfl hM₁ (by omega) le_rfl
    have h₃ : n ! ≤ (e + 3) ^ 1 * M ^ (e + 3) := by exact_mod_cast h₁
    have := Nat.self_le_factorial n
    omega
  rw [not_le] at w755455
  have hx₀ : x ≠ 0 := by
    rintro rfl
    simp only [abs_zero] at w755455
    omega
  obtain ⟨c, w215133⟩ : ∃ c : ℤ, c = ((e + 2 : ℕ) : ℤ) ^ (e + 2) * P.coeff (e + 2) ^ (e + 1) :=
    ⟨_, rfl⟩
  obtain ⟨z, w287964⟩ : ∃ z : ℤ, z = ((e + 2 : ℕ) : ℤ) * P.coeff (e + 2) * x + P.coeff (e + 1) :=
    ⟨_, rfl⟩
  have hc : c ≠ 0 := by
    rw [w215133]
    exact mul_ne_zero (pow_ne_zero _ (by omega)) (pow_ne_zero _ ha)
  have w916902 : 2 * c.natAbs ≤ L := by
    have : (P.coeff (e + 2)).natAbs ≤ M := by
      have : ((P.coeff (e + 2)).natAbs : ℤ) ≤ M := by rw [Int.natCast_natAbs]; exact haM
      exact_mod_cast this
    rw [hL, w215133, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this _))).trans
      (w598401 (by omega) hM₁ (by omega) (by omega))
  have hsum : z ^ (e + 2) + (c * (n ! : ℤ) - z ^ (e + 2)) = c * (n ! : ℤ) := by ring
  by_cases hr : c * (n ! : ℤ) - z ^ (e + 2) = 0
  · left
    have := w609465 c z (e + 2) n (by omega) hc (by linarith)
    omega
  right
  have hR : |c * (n ! : ℤ) - z ^ (e + 2)| ≤ L * |x| ^ e := by
    have := hD P e M hP hM x hx₀
    rwa [hx, ← w215133, ← w287964, ← hL] at this
  have hxz : |x| ≤ |z| := by
    have h₁ : 1 ≤ |P.coeff (e + 2)| := Int.one_le_abs ha
    have h₂ : |P.coeff (e + 1)| ≤ M := hM _
    have h₃ : (2 : ℤ) * |x| ≤ ((e + 2 : ℕ) : ℤ) * |P.coeff (e + 2)| * |x| := by
      gcongr
      push_cast
      nlinarith
    have h₄ := abs_sub_abs_le_abs_sub (((e + 2 : ℕ) : ℤ) * P.coeff (e + 2) * x) (-P.coeff (e + 1))
    rw [sub_neg_eq_add, abs_neg, ← w287964, abs_mul, abs_mul, Nat.abs_cast] at h₄
    linarith
  have hz : z ≠ 0 := by
    rintro rfl
    exact hx₀ (abs_nonpos_iff.mp (hxz.trans_eq abs_zero))
  have hF : |c| * (n ! : ℤ) ≤ |z| ^ (e + 2) + |c * (n ! : ℤ) - z ^ (e + 2)| := by
    rw [← abs_of_nonneg (by positivity : (0 : ℤ) ≤ n !), ← abs_mul, ← hsum, ← abs_pow,
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ n !)]
    exact abs_add_le _ _
  have w120066 : |c| ≤ L := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (by omega : c.natAbs ≤ L)
  have hL₂ : 2 ≤ L := by
    simpa [hL] using w598401 (b := 1) (d := e + 2) (k := 0)
      (j := 0) (by omega) hM₁ (by omega) (by omega)
  have hB := hK z _ c (e + 2) n (by omega) hz hr hc hsum
  have key := w998234 (F := (n ! : ℝ)) (L := (L : ℝ)) (by positivity)
    (by exact_mod_cast hL₂) (by exact_mod_cast Int.one_le_abs hz) (abs_nonneg _)
    (by exact_mod_cast hR.trans (by gcongr)) (by exact_mod_cast Int.one_le_abs hc)
    (by exact_mod_cast w120066) (by positivity) (by exact_mod_cast hF) hB
  have w083233 : n ! ≤ (K ^ 2 * L ^ 9) ^ (e + 2) * (256 ^ (e + 2)) ^ n := by exact_mod_cast key
  exact hG n _ _ (Nat.one_le_pow _ _ (by norm_num)) w083233

end w387988.w902596
