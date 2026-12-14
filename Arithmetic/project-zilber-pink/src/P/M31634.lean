import P.M86032
import P.M86607
import P.M78803
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.A
open Matrix w063846 K
open w933418 (w940399 v159054 v083616 w467740 w605271 w289150)
variable {D : w063846} {C : D.v410370} {p M M' d d' : ℕ} {y y' y'' z z' : w295602 D.n ℝ} {α β : w427199 D.n ℚ} {γ γ' : w473129 D.n}
  {a a' a'' b k k' η : w427199 D.n (w119390 p)}
def w201125 : Prop := w786381 (w185926 := (w399838.Y.v836415 8)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => ∀ d α, w940399 D D d α → w342685 p α ∈ w784683 D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.w662836 x y E →
  ∃ g ∈ w476069.G e.H ⊤ (⊤ : Subring ℂ), E * v083616 α = g * E
section
variable {v : w933418.v921748 p}
variable [Fact p.Prime] {s : w933418.v088177} {c : w289150 v C s M} {x x' : c.R →+* v.V} {E E' : Matrix (Fin s.N) (Fin D.n) ℂ}
end
variable [Fact p.Prime] (e : w579524 D C p)
variable {e}
variable (h3 : 3 < p)
include h3
end w581521.w380013.A
