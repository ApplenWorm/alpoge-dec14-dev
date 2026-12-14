import P.M82773
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open MvPolynomial IntermediateField Filter E291425 Pointwise Classical
noncomputable section
variable {κ Φ : Type} [Field κ] [Field Φ] [Algebra κ Φ]


def w089809 (a : Finset Φ) : Prop := ∃ x ∈ a, x ≠ 0
def w746121 (a : Finset Φ) : Set Φ := v343061 fun x : a => (x : Φ)
def v798554 (v : w877358 κ Φ) (a : Finset Φ) : ℤ := WithZero.log (a.sup v.val)
def w564173 (v : w877358 κ Φ) (a : Finset Φ) : Finset (v949032 v) := a.image fun x => v040221 v (x * v.w405995 ^ v798554 v a)

end
end w955610
