import P.M46991

namespace w439130.Flat
open NumberField Module

def w297938 (A B : ℝ) (C E : ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  w351061.ht x ≤ A * w351061.w647290 x + B * (Real.log |(discr F : ℝ)| / finrank ℚ F) + C * (1 + Real.log (finrank ℚ F)) ^ E

def w780692 (C : ℕ → ℕ) (E : ℕ) : Prop := ∀ t : ℕ, w297938 (2 + 1 / (t + 1)) (2 + 1 / (t + 1)) (C t) E

def w915987 (B C E : ℕ → ℕ) : Prop := ∀ t : ℕ, w297938 (1 + 1 / (t + 1)) (B t) (C t) (E t)

end w439130.Flat
