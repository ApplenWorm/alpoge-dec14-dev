module
public import Mathlib

@[expose] public section

namespace w351061
open MvPolynomial

def w034135 : Prop := ∀ (N q : ℕ) (F : Type) [Field F] [NumberField F]
  (f : Fin (N + 1) → MvPolynomial (Fin (N + 1)) F)
  (φ : Projectivization F (Fin (N + 1) → F) → Projectivization F (Fin (N + 1) → F)),
  2 ≤ q → (∀ l, (f l).IsHomogeneous q) →
  (∀ x : Fin (N + 1) → AlgebraicClosure F, (∀ l, aeval x (f l) = 0) → x = 0) →
  (∀ (x : Fin (N + 1) → F) (hx : x ≠ 0) (hy : (fun l => eval x (f l)) ≠ 0),
    φ (Projectivization.mk F x hx) = Projectivization.mk F (fun l => eval x (f l)) hy) →
  {P | (Set.range fun n : ℕ => φ^[n] P).Finite}.encard ≤ ack 34 (N + q + Module.finrank ℚ F + 5)

end w351061
