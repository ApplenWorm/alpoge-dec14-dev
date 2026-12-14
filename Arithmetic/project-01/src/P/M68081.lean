import P.M06462
import P.M97962
import P.M97660
import P.M79121
import P.M74934
import P.M12958
import P.M18569
import P.M29018
import P.M22594

namespace w309431.w536585

open v790910 Matrix Complex Filter Topology Polynomial
open w353565 (w867079)
variable {ν ι A : Type} [Fintype ν] [Fintype ι] [AddCommGroup A]

structure v200799 (π : (ν → ℂ) →+ A) (f : (ν → ℂ) → ι → ℂ) : Prop where
  w069986 : Function.Surjective π
  diff : Differentiable ℂ f
  ne : ∀ z, f z ≠ 0
  inj : ∀ z w, w867079 (f z) (f w) ↔ π z = π w
  w729444 : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  w115587 : ∃ K, IsCompact K ∧ ∀ z, ∃ w ∈ K, π z = π w

def w946834 (π : (ν → ℂ) →+ A) : Prop := ∀ᶠ z in 𝓝[≠] 0, π z ≠ 0

end w309431.w536585
