module
public import P.M40439

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma w696332 (d D : ℕ) (h : ℝ) (hd : 1 ≤ d) (hD : 1 ≤ D) (hh : 0 ≤ h) :
    (10 : ℝ) ^ 12 ≤ w484341 d D h := by
  unfold w484341
  set b : ℝ := 10 ^ 12 * (d : ℝ) ^ 7 * 2 ^ d * 144 ^ (2 * d) * (D : ℝ) ^ 8 * (h + 1) ^ 2 with hb
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have h7 : (1 : ℝ) ≤ (d : ℝ) ^ 7 := one_le_pow₀ hd'
  have h2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have w550075 : (1 : ℝ) ≤ 144 ^ (2 * d) := one_le_pow₀ (by norm_num)
  have w714929 : (1 : ℝ) ≤ (D : ℝ) ^ 8 := one_le_pow₀ hD'
  have w004599 : (1 : ℝ) ≤ (h + 1) ^ 2 := one_le_pow₀ (by linarith)
  have w900836 : (10 : ℝ) ^ 12 ≤ b := by
    have w552430 : (1 : ℝ) ≤ (d : ℝ) ^ 7 * 2 ^ d := one_le_mul_of_one_le_of_one_le h7 h2
    have w490899 : (1 : ℝ) ≤ (d : ℝ) ^ 7 * 2 ^ d * 144 ^ (2 * d) :=
      one_le_mul_of_one_le_of_one_le w552430 w550075
    have w067666 : (1 : ℝ) ≤ (d : ℝ) ^ 7 * 2 ^ d * 144 ^ (2 * d) * (D : ℝ) ^ 8 :=
      one_le_mul_of_one_le_of_one_le w490899 w714929
    have w264725 : (1 : ℝ) ≤ (d : ℝ) ^ 7 * 2 ^ d * 144 ^ (2 * d) * (D : ℝ) ^ 8 * (h + 1) ^ 2 :=
      one_le_mul_of_one_le_of_one_le w067666 w004599
    have : b = 10 ^ 12 * ((d : ℝ) ^ 7 * 2 ^ d * 144 ^ (2 * d) * (D : ℝ) ^ 8 * (h + 1) ^ 2) := by
      rw [hb]; ring
    rw [this]
    nlinarith
  calc (10 : ℝ) ^ 12 ≤ b := w900836
    _ = b ^ 1 := (pow_one b).symm
    _ ≤ b ^ (4 * d) := pow_le_pow_right₀ (by linarith) (by omega)

private lemma w011406 (p : ℕ) (hp : 2 ≤ p) : (1 / 4 : ℝ) < log p ^ 3 := by
  have h2 : log 2 ≤ log (p : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hp)
  have w673184 : (0.69 : ℝ) < log p := by linarith [Real.log_two_gt_d9]
  have h3 : (0.69 : ℝ) ^ 3 < log p ^ 3 := pow_lt_pow_left₀ w673184 (by norm_num) (by norm_num)
  norm_num at h3 ⊢
  linarith

theorem w948392 (d D : ℕ) (h : ℝ) (p : ℕ) (hd : 1 ≤ d) (hD : 1 ≤ D)
    (hh : 0 ≤ h) (hp : 2 ≤ p) (hle : (p : ℝ) ^ (1 / 4 : ℝ) ≤ 3 * w484341 d D h) :
    (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * d * w484341 d D h * (h + log p ^ 3) := by
  set B := w484341 d D h with hB
  set X := h + log (p : ℝ) ^ 3 with hX
  have w892903 : (10 : ℝ) ^ 12 ≤ B := w696332 d D h hd hD hh
  have w284504 : (1 / 4 : ℝ) < X := by have := w011406 p hp; rw [hX]; linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have w311473 : (1 / 4 : ℝ) ≤ d * X := by nlinarith
  have h3 : (3 : ℝ) ≤ 10 ^ 40 * d * X := by nlinarith
  calc (p : ℝ) ^ (1 / 4 : ℝ) ≤ 3 * B := hle
    _ ≤ (10 ^ 40 * d * X) * B := mul_le_mul_of_nonneg_right h3 (by linarith)
    _ = 10 ^ 40 * d * B * X := by ring

theorem w002515 (d D : ℕ) (h : ℝ) (p : ℕ) (hd : 1 ≤ d) (hD : 1 ≤ D)
    (hh : 0 ≤ h) (hp : 2 ≤ p) (hp' : p < 1000) :
    (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * d * w484341 d D h * (h + log p ^ 3) := by
  have w961547 : (p : ℝ) < 1000 := by exact_mod_cast hp'
  have w739788 : (p : ℝ) ≤ (6 : ℝ) ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
    linarith
  have w911673 : ((6 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = 6 := by
    rw [← Real.rpow_mul (by norm_num)]
    norm_num
  have w892903 : (10 : ℝ) ^ 12 ≤ w484341 d D h := w696332 d D h hd hD hh
  apply w948392 d D h p hd hD hh hp
  calc (p : ℝ) ^ (1 / 4 : ℝ) ≤ ((6 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) w739788 (by norm_num)
    _ = 6 := w911673
    _ ≤ 3 * w484341 d D h := by linarith

theorem w840230 (d D : ℕ) (h : ℝ) (p l : ℕ) (hd : 1 ≤ d) (hD : 1 ≤ D) (hh : 0 ≤ h)
    (hp : 2 ≤ p) (hl : 5 ≤ l) (w894817 : (l : ℝ) ≤ w484341 d D h)
    (w169087 : (⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ : ℝ) * log l ≤ 10 ^ 34 * d * (h + log p ^ 3)) :
    (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * d * w484341 d D h * (h + log p ^ 3) := by
  set B := w484341 d D h with hB
  set X := h + log (p : ℝ) ^ 3 with hX
  set y := (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) with hy
  have w892903 : (10 : ℝ) ^ 12 ≤ B := w696332 d D h hd hD hh
  have w284504 : (1 / 4 : ℝ) < X := by have := w011406 p hp; rw [hX]; linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have w356582 : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have w463900 : 1 < log (l : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hK0 : (0 : ℝ) ≤ (⌊y⌋₊ : ℝ) := Nat.cast_nonneg _
  have hK : (⌊y⌋₊ : ℝ) ≤ 10 ^ 34 * d * X :=
    le_trans (le_mul_of_one_le_right hK0 w463900.le) w169087
  have w275887 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  have w308160 : (0 : ℝ) < 3 * l := by linarith
  have w754174 : (p : ℝ) ^ (1 / 4 : ℝ) = 3 * l * y := by
    rw [hy]
    field_simp
  have w086572 : (0 : ℝ) ≤ d * X := by nlinarith
  have w311473 : (1 : ℝ) ≤ 4 * (d * X) := by nlinarith
  have h1 : (p : ℝ) ^ (1 / 4 : ℝ) < 3 * l * (10 ^ 34 * d * X + 1) := by
    rw [w754174]
    exact mul_lt_mul_of_pos_left (by linarith) w308160
  have h2 : 3 * (l : ℝ) * (10 ^ 34 * d * X + 1) ≤ 3 * B * (10 ^ 34 * d * X + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by nlinarith)
  have h3 : 3 * B * (10 ^ 34 * d * X + 1) ≤ 3 * B * ((10 ^ 34 + 4) * (d * X)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have h4 : 3 * (10 ^ 34 + 4) * (d * X * B) ≤ (10 : ℝ) ^ 40 * (d * X * B) :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have h5 : 3 * B * ((10 ^ 34 + 4) * (d * X)) = 3 * (10 ^ 34 + 4) * (d * X * B) := by ring
  have w911673 : (10 : ℝ) ^ 40 * (d * X * B) = 10 ^ 40 * d * B * X := by ring
  linarith

end w387988
