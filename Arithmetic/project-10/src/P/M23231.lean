module
public import P.M40494

@[expose] public section

namespace w387988.w304991

private theorem w958388 {Z : ℝ} (w512847 : 0 < Z) (hZ' : Z ≤ 6912) :
    1 / 5 ≤ Z ^ (-(1 : ℝ) / 6) := by
  have h : Z ^ ((1 : ℝ) / 6) ≤ 5 :=
    calc Z ^ ((1 : ℝ) / 6) ≤ ((5 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) :=
          Real.rpow_le_rpow w512847.le (by norm_num; linarith) (by norm_num)
      _ = 5 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [neg_div, Real.rpow_neg w512847.le, one_div]
  exact inv_anti₀ (Real.rpow_pos_of_pos w512847 _) h

private theorem w234654 (B : ℤ) : w444937 0 B = 1 := by
  simp [w444937, w313913]

private theorem w392485 {A : ℤ} (hA : A ≠ 0) : w444937 A 0 = 1728 := by
  have h : w313913 A 0 = 1728 := by
    rw [w313913, w160820]
    push_cast
    field_simp
    ring
  rw [w444937, h]
  rfl

theorem w316835 : w415974 := by
  intro C₁ C₂ w712974 w941219 w513829 n X Z hX w512847 S hS
  have w247349 : 0 < Z := by linarith
  have hXZ : 0 ≤ X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by positivity
  simp only [w868402]
  push_cast
  rcases le_or_gt Z 6912 with w796781 | w718250
  · have hcard := w941219 n X hX S fun q hq => ⟨(hS q hq).1, (hS q hq).2.1, (hS q hq).2.2.1⟩
    have w462571 : X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) ≤ X ^ (1 + 1 / ((n : ℝ) + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    have w642657 := w958388 w247349 w796781
    have w313712 : 1 ≤ 5 * Z ^ (-(1 : ℝ) / 6) := by linarith
    calc (S.card : ℝ) ≤ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := hcard
      _ ≤ C₂ n * (X ^ (1 + 1 / ((n : ℝ) + 1)) * (5 * Z ^ (-(1 : ℝ) / 6))) := by
          gcongr
          exact w462571.trans (le_mul_of_one_le_right (by positivity) w313712)
      _ ≤ 5 * (C₁ n + C₂ n) * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (C₁ n)) hXZ]
  · have w286148 : ∀ q ∈ S, w706682 X (Z / 6912) q.1 q.2 := by
      intro q hq
      obtain ⟨w418967, hD, hN, hj⟩ := hS q hq
      have hA : q.1 ≠ 0 := by
        intro h
        rw [h, w234654] at hj
        push_cast at hj
        linarith
      have hB : q.2 ≠ 0 := by
        intro h
        rw [h, w392485 hA] at hj
        push_cast at hj
        linarith
      refine ⟨w418967, hA, hB, hD, hN, ?_⟩
      rw [div_le_iff₀ (by norm_num)]
      calc Z ≤ w444937 q.1 q.2 := hj
        _ ≤ ((6912 * w326043 q.1 q.2 : ℕ) : ℝ) := by exact_mod_cast w513829 q.1 q.2 hD
        _ = w326043 q.1 q.2 * 6912 := by push_cast; ring
    have hcard :=
      w712974 n X (Z / 6912) hX (by rw [le_div_iff₀ (by norm_num)]; linarith) S w286148
    have w642657 := w958388 (Z := 6912) (by norm_num) le_rfl
    have w509380 : 0 ≤ Z ^ (-(1 : ℝ) / 6) := by positivity
    have hc : (Z / 6912) ^ (-(1 : ℝ) / 6) ≤ 5 * Z ^ (-(1 : ℝ) / 6) := by
      rw [Real.div_rpow w247349.le (by norm_num), div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left w642657 w509380]
    calc (S.card : ℝ)
        ≤ C₁ n * X ^ (1 + 1 / ((n : ℝ) + 1)) * (Z / 6912) ^ (-(1 : ℝ) / 6) := hcard
      _ ≤ C₁ n * X ^ (1 + 1 / ((n : ℝ) + 1)) * (5 * Z ^ (-(1 : ℝ) / 6)) := by gcongr
      _ ≤ 5 * (C₁ n + C₂ n) * X ^ (1 + 1 / ((n : ℝ) + 1)) * Z ^ (-(1 : ℝ) / 6) := by
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (C₂ n)) hXZ]

end w387988.w304991
