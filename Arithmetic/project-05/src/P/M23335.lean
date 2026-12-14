module
public import P.M29757

@[expose] public section

namespace w387988

private theorem w652436 {y : ℝ} (hy : 0 ≤ y) (e : ℝ) : (y ^ e) ^ 4 = y ^ (4 * e) := by
  rw [← Real.rpow_mul_natCast hy, mul_comm]; norm_num

theorem w045642 {K : ℝ} (hK : 0 < K)
    (hM : w356243 (1 / 4) K) {k : ℕ} (hk : 1 ≤ k)
    (w966832 : K ^ 4 * 12 ^ 5 < (1024 / 729) ^ k) (q : ℤ) :
    ((3 : ℝ) / 4) ^ k < |((3 : ℝ) / 2) ^ k - q| := by
  refine lt_of_not_ge fun hle => ?_
  have h := hM 3 2 k q le_rfl (by norm_num) (by norm_num) hk
  push_cast at h
  have hx := abs_nonneg (((3 : ℝ) / 2) ^ k - q)
  have h4 := pow_le_pow_left₀ (by positivity)
    (h.trans (Real.rpow_le_rpow hx hle (by norm_num))) 4
  rw [div_pow, mul_pow, w652436 (by positivity), w652436 (by positivity),
    w652436 (by positivity), show (4 : ℝ) * -(k * (1 / 4)) = -k by ring,
    show (4 : ℝ) * (1 + 1 / 4) = (5 : ℕ) by norm_num, Real.rpow_neg (by norm_num)] at h4
  simp only [Real.rpow_natCast] at h4
  rw [div_le_iff₀ (by positivity), inv_le_iff_one_le_mul₀ (by positivity)] at h4
  have w759487 : ((1024 : ℝ) / 729) ^ k * (((3 : ℝ) / 4) ^ k) ^ 5 * 3 ^ k = 1 := by
    rw [← pow_mul, mul_comm k 5, pow_mul, ← mul_pow, ← mul_pow]; norm_num
  refine w966832.not_ge ?_
  calc ((1024 : ℝ) / 729) ^ k = (1024 / 729) ^ k * 1 := (mul_one _).symm
    _ ≤ (1024 / 729) ^ k * (((3 / 4) ^ k) ^ 5 * (K ^ 4 * (2 * 3 * 2) ^ 5) * 3 ^ k) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = K ^ 4 * 12 ^ 5 * ((1024 / 729) ^ k * ((3 / 4) ^ k) ^ 5 * 3 ^ k) := by ring
    _ = K ^ 4 * 12 ^ 5 := by rw [w759487, mul_one]

theorem w930518 : w851227 := by
  rintro ⟨K, hK, hM⟩
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (K ^ 4 * 12 ^ 5) (by norm_num : (1 : ℝ) < 1024 / 729)
  exact ⟨k₀ + 1, fun k hk => w045642 hK hM (by omega)
    (hk₀.trans_le (pow_le_pow_right₀ (by norm_num) (by omega)))⟩

end w387988
