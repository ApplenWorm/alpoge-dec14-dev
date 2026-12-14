import Mathlib
import P.M33870
import P.M62015
import P.M58424
import P.M73131
import P.M59637
import P.M07617

namespace v648205
namespace w122608

open Complex

theorem w137561 (a b : ℕ → ℝ) (l n : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (ha : ∀ k : ℕ, 0 ≤ a k) (ha0 : a 0 = 0) (w350689 : a 1 = 0)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (w539633 : ∀ k : ℕ, k.Prime → b k = a k * Real.log k)
    (w946843 : ∀ k : ℕ, b k ≤ n * ArithmeticFunction.vonMangoldt k)
    (hψ : ∀ t : ℝ, 16 ≤ t →
      |∑ k ∈ Finset.Iic ⌊t⌋₊, b k - t| ≤ w863520 l n 1 t + 2 * l * Real.log t) (x : ℝ) (hx : 2 ≤ x) :
    |∑ k ∈ Finset.Iic ⌊x⌋₊, a k - w670450 x| ≤ 3 / 2 * √x * (l + n * Real.log x) := by
  rcases le_or_gt x 3000 with h | h
  · exact w301376 a b l n hl hn ha ha0 w350689 hb w539633 w946843 x hx h
  · have w306891 : (16 : ℝ) ≤ x := by linarith
    exact (w773737                     a b l n hl hn ha ha0 w350689 hb w539633 w946843 hψ x w306891).trans
      (w490009 l                       n x hl hn h.le)

end w122608
end v648205
