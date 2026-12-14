module
public import P.M04309

@[expose] public section

namespace w439130.v447140

theorem w799232 : w056969 := by
  intro n r v hn hr hnr w573381
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have w867565 : (0 : ℝ) ≤ n * v / r := by positivity
  by_cases h : v ≤ r ^ 2
  · have hk : w870789 r v = 1 := by rw [w870789, if_pos h]
    have he : w166787 r v = v := by rw [w166787, hk, Nat.div_one]
    refine ⟨by rw [he]; exact h, by  rw [hk, he, one_mul], ?_⟩
    rw [hk, he, one_mul, ← tsub_tsub_eq_min v (n - 1), Nat.cast_sub (Nat.sub_le v (n - 1))]
    linarith
  · push_neg at h
    obtain ⟨k, w082246⟩ : ∃ k, k = v / r := ⟨_, rfl⟩
    have hk : w870789 r v = k := by rw [w870789, if_neg (not_le.mpr h), w082246]
    have hdm : r * k + v % r = v := by rw [w082246]; exact Nat.div_add_mod v r
    have w245098 : v % r < r := Nat.mod_lt v (by omega)
    have w227885 : r * r ≤ v := by nlinarith
    have hrk : r ≤ k := by
      rw [w082246]; exact (Nat.le_div_iff_mul_le (by omega)).2 w227885
    have hlo : r * k ≤ v := by omega
    have hhi : v < (r + 1) * k := by nlinarith
    have he : w166787 r v = r := by
      rw [w166787, hk]
      have w532320 : 0 < k := by omega
      apply le_antisymm
      · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul w532320).2 hhi)
      · exact (Nat.le_div_iff_mul_le w532320).2 hlo
    have hrv : r ≤ v := by nlinarith
    have w159613 : min v (n - 1) = n - 1 := min_eq_right (by omega)
    refine ⟨by rw [he]; nlinarith, by rw [hk, he, mul_comm]; exact hlo, ?_⟩
    rw [hk, he, w159613, Nat.cast_mul, Nat.cast_sub (show n - 1 ≤ r by omega), Nat.cast_sub hn, Nat.cast_one]
    have hv' : (v : ℝ) = r * k + (v % r : ℕ) := by exact_mod_cast hdm.symm
    have hs : ((v % r : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast w245098
    have w434761 : (r : ℝ) ≤ k := by exact_mod_cast hrk
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have w888618 : (r : ℝ) * k ≤ v := by exact_mod_cast hlo
    have hnk : (n : ℝ) * k ≤ n * v / r := by
      rw [le_div_iff₀ hr0]
      nlinarith [mul_le_mul_of_nonneg_left w888618 (by linarith : (0 : ℝ) ≤ n)]
    nlinarith

end w439130.v447140
