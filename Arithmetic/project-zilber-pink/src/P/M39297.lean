import Mathlib
import P.M33870
import P.M62015
import P.M67446

namespace v648205
namespace Core
namespace w626129

open Complex Filter Topology Metric

private lemma w675957 (f : ℂ → ℂ) (h : w638497 f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℂ, ‖f s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 1, le_max_right _ _, fun s => ?_⟩
  have x0 : 0 ≤ ‖s‖ ^ (3 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  have hM : 0 ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
  calc ‖f s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) := hC s
    _ ≤ max C 1 * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 1 * Real.exp (max C 1 * ‖s‖ ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) x0)) hM

theorem w265196 {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ)
    (hG : ∀ j ∈ S, w638497 (F j)) : w638497 (fun s => ∏ j ∈ S, F j s) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, fun s => ?_⟩
    simp only [Finset.prod_empty, norm_one, one_mul]
    exact Real.one_le_exp (Real.rpow_nonneg (norm_nonneg _) _)
  | insert j S hj ih =>
    have w417284 := ih (fun i hi => hG i (Finset.mem_insert_of_mem hi))
    obtain ⟨C₁, hC₁, h₁⟩ := w675957 _ w417284
    obtain ⟨C₂, hC₂, h₂⟩ := w675957 _ (hG j (Finset.mem_insert_self j S))
    refine ⟨C₁ * C₂ + C₁ + C₂, fun s => ?_⟩
    have x0 : 0 ≤ ‖s‖ ^ (3 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    have h₁s := h₁ s
    simp only at h₁s ⊢
    rw [Finset.prod_insert hj, norm_mul]
    calc ‖F j s‖ * ‖∏ i ∈ S, F i s‖
        ≤ (C₂ * Real.exp (C₂ * ‖s‖ ^ (3 / 2 : ℝ))) * (C₁ * Real.exp (C₁ * ‖s‖ ^ (3 / 2 : ℝ))) :=
          mul_le_mul (h₂ s) h₁s (norm_nonneg _) (by positivity)
      _ = (C₁ * C₂) * Real.exp ((C₁ + C₂) * ‖s‖ ^ (3 / 2 : ℝ)) := by
          rw [add_mul, Real.exp_add]; ring
      _ ≤ (C₁ * C₂ + C₁ + C₂) * Real.exp ((C₁ * C₂ + C₁ + C₂) * ‖s‖ ^ (3 / 2 : ℝ)) :=
          mul_le_mul (by nlinarith)
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by nlinarith) x0))
            (Real.exp_pos _).le (by nlinarith)

end w626129
end Core
end v648205
