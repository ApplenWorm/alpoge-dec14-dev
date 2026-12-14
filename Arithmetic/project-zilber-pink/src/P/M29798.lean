module
public import P.M89851

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace w883580
open w357961

def w891696 (η x : ℝ) : ℝ := max (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) 0 / η

theorem w816795 {η : ℝ} (hη : 0 < η) (x : ℝ) : 0 ≤ w891696 η x :=
  div_nonneg (le_max_right _ _) hη.le

theorem w485259 {η : ℝ} (hη : 0 < η) (x : ℝ) : w891696 η x ≤ 1 / 2 := by
  unfold w891696
  rw [div_le_iff₀ hη]
  have h1 := min_le_left (1 + η / 2 - x) (2 * x - 2 + η / 2)
  have h2 := min_le_right (1 + η / 2 - x) (2 * x - 2 + η / 2)
  apply max_le <;> linarith

theorem w219365 {η x : ℝ} (h : x ≤ 1 - η / 4 ∨ 1 + η / 2 ≤ x) : w891696 η x = 0 := by
  unfold w891696
  have : min (1 + η / 2 - x) (2 * x - 2 + η / 2) ≤ 0 := by
    rcases h with h | h
    · exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (by linarith)
  rw [max_eq_right this, zero_div]

theorem w143927 {η l : ℝ} (hη : 0 < η) (hl : 0 < l) (μ : ℝ) :
    (w080701.v034202 η l μ : ℝ) = η * l * w891696 η (μ / l) := by
  unfold w080701.v034202 w891696 w080701.v579514 w080701.lo
  rw [Real.coe_toNNReal']
  have e1 : l * (1 + η / 2) - μ = l * (1 + η / 2 - μ / l) := by field_simp
  have e2 : 2 * μ - 2 * (l * (1 - η / 4)) = l * (2 * (μ / l) - 2 + η / 2) := by field_simp; ring
  rw [e1, e2, ← mul_min_of_nonneg _ _ hl.le]
  have w694113 : max (l * min (1 + η / 2 - μ / l) (2 * (μ / l) - 2 + η / 2)) 0 =
      l * max (min (1 + η / 2 - μ / l) (2 * (μ / l) - 2 + η / 2)) 0 := by
    rw [mul_max_of_nonneg _ _ hl.le, mul_zero]
  rw [w694113]
  field_simp

theorem w598731 {η l : ℝ} (w458178 : 0 < η) (hη : η ≤ 1 / 5) (hl : 0 < l) :
    w080701.w247121 η l ⊆ Set.Icc (l / 2) (2 * l) := by
  intro μ hμ
  simp only [w080701.w247121, w080701.lo, w080701.v579514, Set.mem_Ioo] at hμ
  constructor <;> nlinarith [hμ.1, hμ.2]

end w883580
