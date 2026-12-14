import P.M62437

noncomputable section

open NumberField Module Polynomial

namespace w439130.w705092.w564828
open v746865

namespace w297339

theorem w937187 (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {x y : ℝ}
    (h : finrank ℚ E * x ≤ y) : finrank ℚ F * x ≤ y / finrank F E := by
  have hE := finrank_mul_finrank ℚ F E
  have hpos : 0 < finrank F E := Nat.pos_of_mul_pos_left (hE ▸ finrank_pos (R := ℚ) (M := E))
  rw [le_div_iff₀ (Nat.cast_pos.2 hpos), mul_right_comm, ← Nat.cast_mul, hE]
  exact h

end w297339

theorem w971559 : w329707 := by
  intro hD hH hP hF d hd
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 0 < n := by omega
  obtain ⟨B, hB, hH⟩ := hH n (by omega)
  refine ⟨(n + 1) * (Real.log (2 * n : ℕ) + (B + n * Real.log 2)), fun M => ?_⟩
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (Real.exp ((n + 1) * (|M| + B))) one_lt_two
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (n + 1) ^ (n + 1) + 2 ^ j := ⟨_, rfl⟩
  have hN₀ : 0 < N := by rw [hN]; positivity
  obtain ⟨F, _, _, u, hu, hr, hdisc⟩ := hF (n + 1) N n.succ_pos hN₀
  have hsub : u ^ (n + 1) - (n + 1) ^ (n + 1) = 2 ^ j := by
    rw [hu, hN]
    push_cast
    ring
  have hint : IsIntegral ℤ u := IsIntegral.of_pow n.succ_pos (hu ▸ isIntegral_natCast N)
  obtain ⟨E, _, _, _, α, hα, w728137⟩ := (hD n F u hn).2.2.2
    (by rw [← sub_ne_zero, hsub]; exact pow_ne_zero _ two_ne_zero)
  obtain ⟨hfin, hsum⟩ := hP n F u (2 * n) hn (by omega) hint fun w hw => by
    rw [hsub]
    exact w961604 w n j hw
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log N / (n + 1) := ⟨_, rfl⟩
  have hd₀ : (0 : ℝ) < n + 1 := by positivity
  have hL₁ : |M| + B ≤ L := by
    rw [hL, le_div_iff₀' hd₀, Real.le_log_iff_exp_le (Nat.cast_pos.2 hN₀), hN]
    push_cast
    exact hj.le.trans (le_add_of_nonneg_left (by positivity))
  have w354342 : Real.exp L ^ (n + 1) = N := by
    rw [← Real.exp_nat_mul, hL, Nat.cast_succ, mul_div_cancel₀ _ hd₀.ne', Real.exp_log (Nat.cast_pos.2 hN₀)]
  have hM := abs_nonneg M
  have w244452 := w297339.w937187 F E <| hH E _ α (Real.exp L) hint.algebraMap w728137
    (by linarith [Real.add_one_le_exp L]) fun v => by
      refine (pow_le_pow_iff_left₀ (Real.exp_pos L).le (apply_nonneg v _) n.succ_ne_zero).1 (le_of_eq ?_)
      rw [w354342, ← map_pow, ← map_pow, hu, map_natCast, v.map_natCast]
  rw [Real.log_exp] at w244452
  rw [Nat.cast_succ, add_sub_cancel_right, ← hL] at hdisc
  have hr₁ : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have hr₂ : (finrank ℚ F : ℝ) ≤ n + 1 := by exact_mod_cast hr
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have w463900 : 0 ≤ Real.log (2 * n : ℕ) := Real.log_natCast_nonneg _
  have w220781 : 0 ≤ B + n * Real.log 2 := by have := Real.log_pos one_lt_two; positivity
  have w800715 : |M| ≤ n * L - B := by nlinarith
  refine ⟨F, E, _, inferInstance, _, inferInstance, inferInstance, v220501 n u, α, hr, hα,
    by rw [w187608, w728137], hfin, ?_, hsum.trans ?_, hdisc.trans ?_⟩
  · exact (le_abs_self M).trans (w800715.trans ((le_mul_of_one_le_left (hM.trans w800715) hr₁).trans w244452))
  · exact mul_le_mul hr₂ (le_add_of_nonneg_right w220781) w463900 hd₀.le
  · have := mul_le_mul hr₂ (le_add_of_nonneg_left w463900) w220781 hd₀.le
    linarith

end w439130.w705092.w564828
