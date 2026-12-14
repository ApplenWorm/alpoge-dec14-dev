module
public import P.M77467

public section

namespace w387988

open Height Real

private lemma w834815 (a b x : ℚ) :
    logHeight₁ (a * x + b) ≤
      logHeight₁ x + (totalWeight ℚ * log 2 + logHeight₁ a + logHeight₁ b) := by
  have h₁ := logHeight₁_add_le (a * x) b
  have h₂ := logHeight₁_mul_le a x
  linarith

private lemma w282257 {a : ℚ} (ha : a ≠ 0) (b x : ℚ) :
    logHeight₁ x ≤
      logHeight₁ (a * x + b) + (totalWeight ℚ * log 2 + logHeight₁ a + logHeight₁ b) := by
  have hx : x = a⁻¹ * ((a * x + b) - b) := by field_simp; ring
  have h₁ := logHeight₁_mul_le a⁻¹ ((a * x + b) - b)
  have h₂ := logHeight₁_sub_le (a * x + b) b
  rw [logHeight₁_inv] at h₁
  rw [← hx] at h₁
  linarith

theorem w966543 : w308018 := by
  intro a b ha
  refine ⟨totalWeight ℚ * log 2 + logHeight₁ a + logHeight₁ b, fun x ↦ ?_⟩
  rw [abs_sub_le_iff]
  constructor
  · linarith [w834815 a b x]
  · linarith [w282257 ha b x]

end w387988
