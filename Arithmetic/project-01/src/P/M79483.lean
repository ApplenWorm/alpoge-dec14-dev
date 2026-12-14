import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M27523
import P.M11823
import P.M76893
import P.M29070
import P.M65448
import P.M93975

namespace w239205.T

open CategoryTheory AlgebraicGeometry Matrix w217432 w242173.K w123946 Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : w870640} {e : w340002 →+* ℂ} {B : w589644 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ v790910.w300491 B (e.comp (algebraMap M w340002))} {σ : RingAut ℂ}

theorem w954679 {k : Type} [Field k] {r : ℕ} {E : ℚ → k} {θ : w811617 (Fin g) → k} (h : w702885 r E θ)
    (hr : r.Prime) (h₀ : (r : k) ≠ 0) (hs : w359708 r θ) (he : w841992 E) {a : w811617 (Fin g)} {m : ℕ}
    (hm : (m : k) ≠ 0) (ha : m • a ∈ w829584 _) {c : k}
    (hc : w972854 (r ^ 2) E θ a = c • w972854 (r ^ 2) E θ 0) : a ∈ w829584 _ :=
  w412147.inj h hr h₀ hs he hm ha hc

end w239205.T
