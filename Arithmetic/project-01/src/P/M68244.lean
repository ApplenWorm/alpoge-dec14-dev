import P.M66725
import P.M73618

namespace w439130.w949381.v686540

@[reducible] def w705911 (a : ℕ) : v074912 where
  sz := v298554.w783123 a
  w641148 k := by
    have h : (2 * k + 2) ^ 8 ≤ v298554.w783123 a k :=
      Nat.pow_le_pow_right (by omega) ((show 8 ≤ 3 ^ 2 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h₁ : (2 * k) ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₂ : 2 ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₃ : 2 ^ 5 ≤ (2 * k + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h₄ : (2 * k + 2) ^ 3 * 2 ^ 5 ≤ (2 * k + 2) ^ 8 := (Nat.mul_le_mul_left _ h₃).trans_eq (by ring)
    rw [mul_pow] at h₁
    omega

def w110772 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a →
  Fintype.card κ ≤ a → Fintype.card φ ≤ a → 0 < n → n ≤ a → s ≤ a → a ≤ k → @w885911 (w705911 a) ι κ φ _ _ _ n s k

end w439130.w949381.v686540
