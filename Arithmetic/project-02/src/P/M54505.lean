import P.M20063
import P.M08044

namespace w439130.w949381.w391179

@[reducible] def w337545 (a : ℕ) : v074912 where
  sz := v599322.w783123 a
  w641148 k := by
    have h : (2 * k + 2) ^ 8 ≤ v599322.w783123 a k :=
      Nat.pow_le_pow_right (by omega) (by have : 0 < (a + 1) ^ 4 := by positivity
                                          omega)
    have h₁ : (2 * k) ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₂ : 2 ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₃ : 2 ^ 5 ≤ (2 * k + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h₄ : (2 * k + 2) ^ 3 * 2 ^ 5 ≤ (2 * k + 2) ^ 8 := (Nat.mul_le_mul_left _ h₃).trans_eq (by ring)
    rw [mul_pow] at h₁
    omega
  w623496 d n M := min (w846084.w892680 d n M) (w424983 d n M)
  w521024 _ _ _ := min_le_right _ _

def w110772 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a →
  Fintype.card κ ≤ a → Fintype.card φ ≤ a → 0 < n → n ≤ a → s ≤ a → a ≤ k → @w885911 (w337545 a) ι κ φ _ _ _ n s k

end w439130.w949381.w391179
