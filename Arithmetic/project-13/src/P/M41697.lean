import Mathlib
import P.M18430
import P.M34780
import Q.M49862
import Q.M15210
import Q.M54411
import P.M56484
import P.M71087

open MvPolynomial
open scoped BigOperators
noncomputable section
namespace w439130.w564828
open w357961.w560388.w846893
open w357961.w080701 (w702044)

def w391297 (r N κ : ℕ) : ℕ := (r + 2) ^ 3 * (N + 1) + 4 * κ + 2

def w252312 (j B : ℕ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → B ≤
    Real.log c →
  (1 - 1 / j) * Real.log c < Real.log (w351061.w856042 (a * b * c))

end w439130.w564828
