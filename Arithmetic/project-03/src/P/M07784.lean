module
public import P.M77800

@[expose] public section

noncomputable section
namespace w387988.w898504.w848626
open Finset
open scoped Classical

variable {Ω₁ Ω₂ : Type}

theorem w530038 (μ₁ : w403676 Ω₁) (μ₂ : w403676 Ω₂) (E : Ω₁ × Ω₂ → Prop) :
    (μ₁.v227210 μ₂).w987722 E = ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * μ₁.w987722 fun ω₁ => E (ω₁, ω₂) := by
  unfold w403676.w987722 w403676.v227210
  simp only
  rw [sum_filter, sum_product_right]
  refine sum_congr rfl fun ω₂ _ => ?_
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun ω₁ _ => ?_
  split_ifs <;> ring

theorem w145292 (μ₁ : w403676 Ω₁) (μ₂ : w403676 Ω₂) (h₂ : μ₂.w249543) (E : Ω₁ × Ω₂ → Prop) {κ : ℝ}
    (h : κ ≤ (μ₁.v227210 μ₂).w987722 E) : ∃ ω₂ ∈ μ₂.supp, κ ≤ μ₁.w987722 fun ω₁ => E (ω₁, ω₂) := by
  by_contra w713276
  push Not at w713276
  rw [w530038] at h
  have hsum : ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * ((μ₁.w987722 fun ω₁ => E (ω₁, ω₂)) - κ) = 0 := by
    refine le_antisymm ?_ ?_
    · exact sum_nonpos fun ω₂ hω₂ => mul_nonpos_of_nonneg_of_nonpos (h₂.1 ω₂) (by linarith [w713276 ω₂ hω₂])
    · have : ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * ((μ₁.w987722 fun ω₁ => E (ω₁, ω₂)) - κ) =
          (∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * μ₁.w987722 fun ω₁ => E (ω₁, ω₂)) - κ * ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      rw [this, h₂.2]
      linarith
  have w579418 := (sum_eq_zero_iff_of_nonpos fun ω₂ hω₂ =>
    mul_nonpos_of_nonneg_of_nonpos (h₂.1 ω₂) (by linarith [w713276 ω₂ hω₂])).1 hsum
  have hw : ∀ ω₂ ∈ μ₂.supp, μ₂.w ω₂ = 0 := fun ω₂ hω₂ => by
    rcases mul_eq_zero.1 (w579418 ω₂ hω₂) with h0 | h0
    · exact h0
    · linarith [w713276 ω₂ hω₂]
  have := h₂.2
  rw [sum_eq_zero hw] at this
  norm_num at this

end w387988.w898504.w848626
