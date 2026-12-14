import P.M16617

noncomputable section

namespace w439130.w705092.v746865

open NumberField Height Module Polynomial

theorem w422929 : w893754 := by
  intro hS hD d ε hε
  obtain ⟨B, hB⟩ := hD d ε hε
  refine ⟨max B 0, fun f hm w795580 hdisc α hα β hβ => ?_⟩
  have h1 := (hB f w795580 hdisc α hα β hβ).1
  rw [hm.leadingCoeff, one_mul] at h1
  have w905096 : 1 ≤ w570589 f.discr := (hS.1 f.discr).1
  have w148728 : w570589 f.discr ≤ |(f.discr : ℝ)| := (hS.1 f.discr).2.1 hdisc
  have w285351 : (1 : ℝ) ≤ |(f.discr : ℝ)| := by
    have : (1 : ℤ) ≤ |f.discr| := Int.one_le_abs hdisc
    exact_mod_cast this
  have w354342 : (0 : ℝ) ≤ 1 / ((f.natDegree : ℝ) * ((f.natDegree : ℝ) - 1)) := by
    rcases Nat.eq_zero_or_pos f.natDegree with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ f.natDegree := by exact_mod_cast h
      apply div_nonneg zero_le_one
      apply mul_nonneg (Nat.cast_nonneg _)
      linarith
  have w877478 : w570589 f.discr ≤ w786390 f := by
    unfold w786390
    apply le_min w148728
    have := Real.one_le_rpow w285351 w354342
    nlinarith
  have hdb : 0 < w786390 f := lt_of_lt_of_le (by linarith) w877478
  calc ‖α - β‖ ≤ B * w786390 f * w570589 f.discr ^ ε := h1
    _ ≤ max B 0 * w786390 f * w570589 f.discr ^ ε := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hdb.le)
          (Real.rpow_nonneg (by linarith) _)
    _ ≤ max B 0 * w786390 f * w786390 f ^ ε := by
        gcongr
    _ = max B 0 * w786390 f ^ (1 + ε) := by
        rw [Real.rpow_add hdb, Real.rpow_one, mul_assoc]

end w439130.w705092.v746865
