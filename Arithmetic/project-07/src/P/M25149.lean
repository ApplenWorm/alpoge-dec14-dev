module
public import P.M24388

@[expose] public section

noncomputable section
namespace w439130.w979832.w424628

namespace w193785

theorem w057785 (N : ℕ) (hN : 1 ≤ N) :
    ((Nat.log 2 N : ℕ) : ℝ) ≤ Real.log N / Real.log 2 := by
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ h2]
  have w462571 : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hpos : (0 : ℝ) < ((2 ^ Nat.log 2 N : ℕ) : ℝ) := by positivity
  have := Real.log_le_log hpos w462571
  rw [Nat.cast_pow, Real.log_pow] at this
  simpa using this

theorem v030850 {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) : Real.log x ≤ x ^ δ / δ := by
  have hx0 : 0 < x := by linarith
  have hy : 0 < x ^ δ := Real.rpow_pos_of_pos hx0 δ
  have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 := Real.log_le_sub_one_of_pos hy
  rw [Real.log_rpow hx0] at h1
  rw [le_div_iff₀ hδ]
  linarith

end w193785

open w193785 in
theorem w502611 : w193785 := by
  intro ε hε N hN
  set δ : ℝ := ε / 7 with w930953
  have hδ : 0 < δ := by positivity
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : (0 : ℝ) ≤ N := by linarith
  set y : ℝ := (N : ℝ) ^ δ with w198322
  have hy1 : 1 ≤ y := Real.one_le_rpow hx hδ.le
  have hL := w057785 N hN
  have w463900 := v030850 hx hδ
  have hL' : ((Nat.log 2 N : ℕ) : ℝ) ≤ y / (δ * Real.log 2) := by
    calc ((Nat.log 2 N : ℕ) : ℝ) ≤ Real.log N / Real.log 2 := hL
      _ ≤ (y / δ) / Real.log 2 := div_le_div_of_nonneg_right w463900 h2.le
      _ = y / (δ * Real.log 2) := by rw [div_div]
  have hA : 2 / (δ * Real.log 2) = 14 / (ε * Real.log 2) := by
    rw [w930953]; field_simp; ring
  have w671926 : 0 ≤ 14 / (ε * Real.log 2) := by positivity
  have hbase : (((2 * Nat.log 2 N + 3 : ℕ) : ℝ)) ≤ (14 / (ε * Real.log 2) + 3) * y := by
    push_cast
    have e1 : 2 * ((Nat.log 2 N : ℕ) : ℝ) ≤ 14 / (ε * Real.log 2) * y := by
      calc 2 * ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * (y / (δ * Real.log 2)) := by linarith
        _ = 2 / (δ * Real.log 2) * y := by ring
        _ = 14 / (ε * Real.log 2) * y := by rw [hA]
    nlinarith
  have w462571 := pow_le_pow_left₀ (by positivity) hbase 7
  calc (((2 * Nat.log 2 N + 3 : ℕ) : ℝ)) ^ 7 ≤ ((14 / (ε * Real.log 2) + 3) * y) ^ 7 := w462571
    _ = (14 / (ε * Real.log 2) + 3) ^ 7 * (N : ℝ) ^ ε := by
      have w466528 : y ^ 7 = (N : ℝ) ^ ε := by
        rw [w198322, ← Real.rpow_natCast (x := (N : ℝ) ^ δ), ← Real.rpow_mul hx0, w930953]
        norm_num
      rw [mul_pow, w466528]

end w439130.w979832.w424628
