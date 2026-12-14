module
public import P.M04735

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580

theorem w700128 (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) : v108763 j I m μ ≤ 1 := by
  unfold v108763
  split_ifs
  · by_cases hμ : μ ∈ I <;> simp [Set.indicator, hμ]
  · simp

theorem w003311 {j n : ℕ} (hjn : j ≤ n) {I : Set ℝ} (hI : MeasurableSet I) : w849085 n (v108763 j I) := by
  refine ⟨fun m => ?_, ⟨1, w700128 j I⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold v108763
    split_ifs
    · exact measurable_one.indicator hI
    · exact measurable_const
  · unfold v108763
    split_ifs with h1 h2 <;> first | exact le_rfl | (exfalso; omega) | simp
  · simp only [v108763, ite_eq_right_iff]
    intro h
    omega

theorem w037122 (I : Set ℝ) : v108763 0 I = 0 := by
  funext m
  simp [v108763]

end w883580
