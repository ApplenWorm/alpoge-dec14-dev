import P.M64755
import P.M56423
import P.M15099

namespace w439130.v850939.v215566

open w351061 w387988 w387988.w007212  Real

theorem w322033 : w906181 :=
  w190578 w137817 w174176

theorem w365301 : w664447 :=
  w345268 w137817 w040551

theorem w066376 (n : ℕ) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : w588313 W)
    (B : ℝ) (hB : B = w707298 (1 / ((n + 5 : ℕ) + 1)) (w439130.w363232.w704592 (n + 5))
      (v579723 (W.baseChange ℚ))) :
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12 ∧ w217776 W ≤ log B ∧
      ∀ k : ℕ, 1 ≤ k → (w283458 W : ℝ) ≤ (2 * k) ^ 2 ^ k * B ^ (12 / k : ℝ) := by
  subst hB
  refine w322033 _ _ (by positivity) ?_ ?_ (w439130.w363232.w169102 (n + 5)) W hΔ hW _ rfl
  · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  · exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ w719260 2 (12 * (n + 5) + 90))

end w439130.v850939.v215566
