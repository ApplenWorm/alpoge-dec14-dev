import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M27523
import P.M11823
import P.M76893
import P.M83603
import P.M52004
import P.M29784
import P.M02552
import P.M62452
import P.M06525
import P.M63081

namespace w239205.T

open CategoryTheory AlgebraicGeometry Matrix w217432 w242173.K w123946 Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : w870640} {e : w340002 →+* ℂ} {B : w589644 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ v790910.w300491 B (e.comp (algebraMap M w340002))} {σ : RingAut ℂ}
namespace w407663

section
open MvPolynomial w136695

end

open w561525

end w407663

open w407663

theorem w389528 {k : Type} [Field k] {r : ℕ} {E : ℚ → k} {θ : w811617 (Fin g) → k} (h : w702885 r E θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : w359708 r θ) : w462184 r (w972854 (r ^ 2) E θ) := w236427 h hr h₀ hs

end w239205.T
