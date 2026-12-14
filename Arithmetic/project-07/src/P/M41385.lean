module
public import P.M88718

@[expose] public section

namespace w439130.v648205.w626428

namespace w481634

theorem w368065 (C : ℝ) : ∃ N : ℕ, 2 ≤ N ∧ C * N / Real.sqrt (Real.log N) < N := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 2 (Real.exp (C ^ 2 + 1)))
  have h2 : (2 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
  have w354342 : Real.exp (C ^ 2 + 1) < N := lt_of_le_of_lt (le_max_right _ _) hN
  have w128625 : (0 : ℝ) < N := by linarith
  have w463900 : C ^ 2 + 1 < Real.log N := by
    rw [Real.lt_log_iff_exp_lt w128625]; exact w354342
  have hC : |C| < Real.sqrt (Real.log N) := by
    rw [Real.lt_sqrt (abs_nonneg C), sq_abs]; linarith
  have hs : 0 < Real.sqrt (Real.log N) := lt_of_le_of_lt (abs_nonneg C) hC
  refine ⟨N, by exact_mod_cast h2.le, ?_⟩
  rw [div_lt_iff₀ hs]
  calc C * N ≤ |C| * N := mul_le_mul_of_nonneg_right (le_abs_self C) w128625.le
    _ < Real.sqrt (Real.log N) * N := mul_lt_mul_of_pos_right hC w128625
    _ = N * Real.sqrt (Real.log N) := mul_comm _ _

end w481634

open w481634 in
theorem w266775 : w896614 := by
  intro f ⟨C, hC⟩
  by_contra h
  push Not at h
  obtain ⟨N, hN2, hlt⟩ := w368065 C
  set T : Finset ℚ := (Finset.range (N + 1)).image (fun n : ℕ => (n : ℚ)) with hT
  have hcard : T.card = N + 1 :=
    by rw [hT, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hmem : ∀ r ∈ T, r ∈ Set.range (val f) ∧ |(r : ℝ)| ≤ N := by
    intro r hr
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hr
    refine ⟨h n, ?_⟩
    have : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
    exact_mod_cast this
  have hb := hC N (by exact_mod_cast hN2) T hmem
  rw [hcard] at hb
  push_cast at hb
  linarith

end w439130.v648205.w626428
