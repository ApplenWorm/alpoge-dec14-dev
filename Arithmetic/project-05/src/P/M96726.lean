module
public import P.M29757

@[expose] public section

namespace w387988

private theorem w471417 {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    (1 : ℚ) / n ≤ 1 / m :=
  one_div_le_one_div_of_le (by exact_mod_cast hm) (by exact_mod_cast hmn)

private theorem w007032 {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : (1 : ℚ) / p + 1 / q < 1) : (1 : ℚ) / p + 1 / q ≤ 5 / 6 := by
  have hp0 : (0 : ℚ) < 1 / p := by positivity
  have w190203 : (0 : ℚ) < 1 / q := by positivity
  obtain hp1 | hp2 := lt_or_ge p 2
  · obtain rfl : p = 1 := by omega
    simp only [Nat.cast_one, div_one] at h
    linarith
  obtain w094685 | w423175 := lt_or_ge q 2
  · obtain rfl : q = 1 := by omega
    simp only [Nat.cast_one, div_one] at h
    linarith
  have hp' : (1 : ℚ) / p ≤ 1 / 2 := by
    simpa using w471417 (m := 2) (by norm_num) hp2
  have hq' : (1 : ℚ) / q ≤ 1 / 2 := by
    simpa using w471417 (m := 2) (by norm_num) w423175
  obtain hp3 | hp3 := le_or_gt 3 p
  · have : (1 : ℚ) / p ≤ 1 / 3 := by
      simpa using w471417 (m := 3) (by norm_num) hp3
    linarith
  obtain hq3 | hq3 := le_or_gt 3 q
  · have : (1 : ℚ) / q ≤ 1 / 3 := by
      simpa using w471417 (m := 3) (by norm_num) hq3
    linarith
  obtain rfl : p = 2 := by omega
  obtain rfl : q = 2 := by omega
  norm_num at h

theorem w010290 : w509468 := by
  intro p q r hp hq hr h
  have hp0 : (0 : ℚ) < 1 / p := by positivity
  have w190203 : (0 : ℚ) < 1 / q := by positivity
  have hr0 : (0 : ℚ) < 1 / r := by positivity
  have w023496 {n : ℕ} (hn : 7 ≤ n) : (1 : ℚ) / n ≤ 1 / 7 := by
    simpa using w471417 (m := 7) (by norm_num) hn
  obtain w310525 | w310525 := le_or_gt 7 r
  · linarith [w007032 hp hq (by linarith), w023496 w310525]
  obtain w150807 | w150807 := le_or_gt 7 q
  · linarith [w007032 hp hr (by linarith), w023496 w150807]
  obtain w122007 | w122007 := le_or_gt 7 p
  · linarith [w007032 hq hr (by linarith), w023496 w122007]
  interval_cases p <;> interval_cases q <;> interval_cases r <;> revert h <;> norm_num

end w387988
