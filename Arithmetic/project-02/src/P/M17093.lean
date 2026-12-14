import P.M62437

noncomputable section

open NumberField Module Polynomial

namespace w439130.w705092.w564828
open v746865

namespace w608852

theorem v560693 (n c : ℕ) : ∃ s : ℕ, 0 < s ∧ s ≤ (n + 1) * (c + (n + 1)) ^ n ∧
    s * c + (n + 1) ^ (n + 1) = (c + (n + 1)) ^ (n + 1) := by
  refine ⟨∑ i ∈ Finset.range (n + 1), (c + (n + 1)) ^ i * (n + 1) ^ (n + 1 - 1 - i),
    Finset.sum_pos (fun i _ => by positivity) Finset.nonempty_range_add_one, ?_, geom_sum₂_mul_add _ _ _⟩
  refine (Finset.sum_le_card_nsmul _ _ ((c + (n + 1)) ^ n) fun i hi => ?_).trans (by simp)
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc (c + (n + 1)) ^ i * (n + 1) ^ (n + 1 - 1 - i) ≤ (c + (n + 1)) ^ i * (c + (n + 1)) ^ (n + 1 - 1 - i) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)
    _ = (c + (n + 1)) ^ n := by rw [← pow_add, Nat.add_sub_cancel, Nat.add_sub_cancel' hi']

end w608852

theorem w397235 : w733607 := by
  intro discr height w473136 d hd
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 2 ≤ n := by omega
  obtain ⟨B, hB, w244452⟩ := height n hn
  refine ⟨B + Real.log (2 * (n * (n + 1))), fun M => ?_⟩
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (max B (Real.exp (M + B))) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨s, hs, hsle, w905690⟩ := w608852.v560693 n (2 ^ j)
  set u : ℕ := 2 ^ j + (n + 1) with hu
  have w844594 : (2 : ℝ) ^ j ≤ u := by exact_mod_cast Nat.le_add_right _ _
  have w955620 : B ≤ u := ((le_max_left _ _).trans hj.le).trans w844594
  have hu0 : (0 : ℝ) < u := by linarith
  have w463900 : M + B ≤ Real.log u := (Real.le_log_iff_exp_le hu0).mpr (((le_max_right _ _).trans hj.le).trans w844594)
  have w823810 : 0 ≤ Real.log u := Real.log_natCast_nonneg u
  have hdiff : (u : ℚ) ^ (n + 1) - (n + 1) ^ (n + 1) = s * 2 ^ j := by
    rw [sub_eq_iff_eq_add]
    exact_mod_cast w905690.symm
  obtain ⟨E, _, _, inst, α, hα, w728137⟩ := (discr n ℚ u (by omega)).2.2.2 (by
    rw [← sub_ne_zero, hdiff]
    positivity)
  rw [map_natCast] at w728137
  clear inst
  obtain ⟨hfin, hsum⟩ := w473136 n ℚ u (2 * (n * s)) (by omega) (by positivity) (isIntegral_natCast u) fun w hw => by
    rw [hdiff, ← mul_assoc, ← Nat.cast_mul]
    exact w961604 w _ j hw
  have hr : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hH : n * Real.log u - B ≤ w266979 α / finrank ℚ E := by
    rw [le_div_iff₀' hr]
    exact w244452 E u α u (isIntegral_natCast u) w728137 w955620 fun v => by simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨E, inferInstance, inferInstance, v220501 n u, α, hα, by rw [w187608, map_natCast, w728137], hfin,
    by nlinarith, hsum.trans ?_⟩
  have hm : Real.log (2 * (n * s) : ℕ) ≤ Real.log (2 * (n * (n + 1))) + n * Real.log u := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have : 2 * (n * s) ≤ 2 * (n * (n + 1)) * u ^ n := by
      rw [mul_assoc, mul_assoc]
      gcongr
    exact_mod_cast this
  rw [finrank_self, Nat.cast_one, one_mul]
  linarith

end w439130.w705092.w564828
