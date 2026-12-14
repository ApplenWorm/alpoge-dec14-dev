import P.M67947
import P.M11648

set_option autoImplicit false
noncomputable section
namespace w581521.w632733.H
open MvPolynomial W
open w703024 (w048350)

def w062234 : Prop := ∀ e n, ∃ c : ℕ, ∀ (κ : Type) [Fintype κ] ω (j : Fin e → κ) o o' q (Q w : ℕ) (B : ℝ), Fintype.card κ ≤ n →
  w407988 ω j o o' q Q w B → ∃ d, d ≠ 0 ∧ w134706 ((Q + B + 2) ^ c) d ∧ w435135 q (ω ∘ j) ((Q + B + 2) ^ c) w (d * (ω o / ω o'))
def w554994 : Prop := ∀ e, ∃ c, w806778 e c

end w581521.w632733.H
