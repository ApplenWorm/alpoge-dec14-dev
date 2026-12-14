module
public import P.M09210
public import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction

@[expose] public section

namespace w439130.v262029.v131027

namespace w478369

theorem w470604 (m : ℕ) :
    (PowerSeries.pentagonalSeries ℂ).coeff m =
      ((PowerSeries.pentagonalSeries ℤ).coeff m : ℂ) := by
  by_cases hm : m ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hm
    simp
  · simp [PowerSeries.coeff_pentagonalSeries_eq_zero ℂ hm,
      PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hm]

end w478369

theorem w610256 : w478369 := by
  refine ⟨fun m => (PowerSeries.pentagonalSeries ℤ).coeff m, ?_, fun q hq => ⟨?_, ?_⟩⟩
  · have h : pentagonal 0 = 0 := by simp [pentagonal_def]
    show (PowerSeries.pentagonalSeries ℤ).coeff 0 = 1
    conv_lhs => rw [← h, PowerSeries.coeff_pentagonalSeries_pentagonal]
    simp
  · refine (summable_geometric_of_lt_one (norm_nonneg q) hq).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun m => ?_
    rw [← w478369.w470604, norm_mul, norm_pow]
    refine mul_le_of_le_one_left (by positivity) ?_
    by_cases hm : m ∈ Set.range pentagonal
    · obtain ⟨k, rfl⟩ := hm
      simp [Int.coe_negOnePow]
    · simp [PowerSeries.coeff_pentagonalSeries_eq_zero ℂ hm]
  · have h := hasSum_eulerFunction_pentagonalSeries hq
    rw [eulerFunction_eq_tprod hq] at h
    simpa only [w478369.w470604] using h

end w439130.v262029.v131027
