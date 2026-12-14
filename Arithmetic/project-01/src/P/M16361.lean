import P.M06476
import P.M39144
import P.M37638

namespace w357067.w409063

open w217432 v790910 Filter Topology Matrix CategoryTheory AlgebraicGeometry
variable {K : w870640} {A : w589644 K} {σ : K →+* ℂ} {V : A.X.left.Opens}
open Limits w412742 w041941 TensorProduct w505485
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem w371546 (P : v790910.w207321 A) : ∃ S : Finset w340002, ∀ g : v419327 K, (∀ z ∈ S, g.1 z = z) → g • P = P := by
  exact w253155 P

end w357067.w409063
