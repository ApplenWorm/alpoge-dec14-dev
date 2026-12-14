import Mathlib
set_option autoImplicit false

namespace w675311.B.w749787
open MvPolynomial IntermediateField
theorem w972899 {K ι : Type} [Field K] [CharZero K] {τ : ι → K} {z : K} (h : z ∈ adjoin ℚ (Set.range τ)) : ∃ a b : MvPolynomial ι ℤ, aeval τ b ≠ 0 ∧ z = aeval τ a / aeval τ b := by
  induction h using adjoin_induction with
  | mem x m => obtain ⟨i, rfl⟩ := m; exact ⟨X i, 1, by simp, by simp⟩
  | algebraMap c => exact ⟨C c.num, C c.den, by simp, by simp [Rat.cast_def]⟩
  | add x y _ _ p q =>
    obtain ⟨a, b, n, rfl⟩ := p
    obtain ⟨a', b', n', rfl⟩ := q
    exact ⟨a * b' + b * a', b * b', by rw [map_mul]; exact mul_ne_zero n n', by rw [div_add_div _ _ n n', map_add, map_mul, map_mul, map_mul]⟩
  | inv x _ p =>
    obtain ⟨a, b, -, rfl⟩ := p
    by_cases z : aeval τ a = 0
    · exact ⟨0, 1, by simp, by simp [z]⟩
    · exact ⟨b, a, z, inv_div _ _⟩
  | mul x y _ _ p q =>
    obtain ⟨a, b, n, rfl⟩ := p
    obtain ⟨a', b', n', rfl⟩ := q
    exact ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero n n', by rw [div_mul_div_comm, map_mul, map_mul]⟩
end w675311.B.w749787
