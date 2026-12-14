module
public import P.M46566

@[expose] public section

namespace w439130.w409989.w451509

open w351061

namespace w311898

theorem w091030 {m : ℕ} (hm : m ≠ 0) : w856042 m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (by unfold w856042; exact Nat.prod_primeFactors_dvd m)

theorem w248976 (m : ℕ) {N : ℕ} (hN : N ≠ 0) : w856042 (m ^ N) = w856042 m := by
  unfold w856042
  rw [Nat.primeFactors_pow m hN]

theorem v900073 {x z N : ℕ} (hN : N ≠ 0) (h : x ^ N ≤ z ^ N) : x ≤ z :=
  (Nat.pow_le_pow_iff_left hN).1 h

theorem w784575 {N X Y Z : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (h : X ^ N + Y ^ N = Z ^ N) : 2 ≤ Z := by
  by_contra w512847
  have w081952 : Z ^ N ≤ 1 := pow_le_one₀ (Nat.zero_le Z) (by omega)
  have hX1 : 1 ≤ X ^ N := Nat.one_le_pow _ _ hX
  have w722820 : 1 ≤ Y ^ N := Nat.one_le_pow _ _ hY
  omega

theorem w141998 {k N Z : ℕ} (w512847 : 2 ≤ Z) (h : Z ^ N ≤ k * Z ^ 6) : N < k + 7 := by
  by_contra hN
  replace hN : k + 7 ≤ N := Nat.le_of_not_lt hN
  have w810743 : 0 < Z ^ 6 := by positivity
  have hsplit : Z ^ N = Z ^ (N - 6) * Z ^ 6 := by
    rw [← pow_add]; congr 1; omega
  have h1 : Z ^ (N - 6) ≤ k := by
    rw [hsplit] at h
    exact Nat.le_of_mul_le_mul_right h w810743
  have h2 : 2 ^ (N - 6) ≤ Z ^ (N - 6) := Nat.pow_le_pow_left w512847 _
  have h3 : 2 ^ (k + 1) ≤ 2 ^ (N - 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : k < 2 ^ k := Nat.lt_two_pow_self
  have h5 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end w311898

open w311898 in
theorem w971595 : w311898 := by
  intro K hK N X Y Z hX hY hXY hsum hN
  have w595136 : N ≠ 0 := by omega
  have hZ2 : 2 ≤ Z := w784575 hX hY hsum
  have hXZ : X ≤ Z := v900073 w595136 (by omega)
  have w079372 : Y ≤ Z := v900073 w595136 (by omega)
  have h := hK 0 (X ^ N) (Y ^ N) (Z ^ N) (by positivity) (by positivity)
    (Nat.Coprime.pow N N hXY) hsum
  have w354342 : (1 : ℝ) + 1 / (((0 : ℕ) : ℝ) + 1) = ((2 : ℕ) : ℝ) := by norm_num
  rw [w354342, Real.rpow_natCast] at h
  have w062432 : w856042 (X ^ N * Y ^ N * Z ^ N) ≤ Z ^ 3 := by
    rw [← mul_pow, ← mul_pow, w248976 _ w595136]
    calc w856042 (X * Y * Z) ≤ X * Y * Z := w091030 (by positivity)
      _ ≤ Z * Z * Z := Nat.mul_le_mul (Nat.mul_le_mul hXZ w079372) le_rfl
      _ = Z ^ 3 := by ring
  have w083233 : Z ^ N ≤ K 0 * w856042 (X ^ N * Y ^ N * Z ^ N) ^ 2 := by exact_mod_cast h
  have hbound : Z ^ N ≤ K 0 * Z ^ 6 := by
    calc Z ^ N ≤ K 0 * w856042 (X ^ N * Y ^ N * Z ^ N) ^ 2 := w083233
      _ ≤ K 0 * (Z ^ 3) ^ 2 := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left w062432 2)
      _ = K 0 * Z ^ 6 := by ring
  have := w141998 hZ2 hbound
  omega

end w439130.w409989.w451509
