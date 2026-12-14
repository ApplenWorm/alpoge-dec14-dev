import P.M92971
import P.M70761
import P.M46152
import P.M28273
import P.M10333
import P.M26042
import P.M55993
import P.M73753
import P.M07877
import P.M94898
set_option autoImplicit false
open Polynomial Filter IntermediateField E291425
open scoped ENNReal
noncomputable section
namespace w744256

def v154339 (a : w340002) : ℝ := w955610.v818239 ![1, a]

def w581013 : Prop := ∀ (E L : Type) [Field E] [Algebra w340002 E] [w030724 w340002 E] [Field L] [Algebra w340002 L] [w030724 w340002 L]
  (φ : E →ₐ[w340002] L) (w : w877358 w340002 L),
  (∀ s : Set L, φ.fieldRange ⊔ adjoin w340002 s = ⊤ → (∀ a ∈ s, ∀ n : ℤ, ∃ b, w.w961495 (a - φ b) n) → v498322 φ w = 1) ∧
  (v498322 φ w = 1 → ∀ (a : L) (n : ℤ), ∃ b, w.w961495 (a - φ b) n) ∧
  ∀ (F : w340002[X]) (x x' : L), 1 ≤ F.natDegree → aeval x F = aeval x' F → adjoin w340002 {x, x'} = ⊤ → w.v121985 x < 0 → w.v121985 x = -1

end w744256
