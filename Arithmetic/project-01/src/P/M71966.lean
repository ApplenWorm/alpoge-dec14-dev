import P.M21651
import P.M21372
set_option autoImplicit false

namespace w249175.Poly
open w439130.w611278

def Over {K : w186652} [NumberField K] (A : w864268 K) (H : ℝ) : Prop :=
  1 ≤ H ∧ ∀ ω : w219925 K A.v777681 A.dim, ω.v703907 → v274497.w716735 K A ω H

def w674139 : Prop := v783589 fun {_ _ A _} c B => A.dim ≠ 0 → (∀ P, v129616 {P} → Over A (B * c.v599583 P)) ∧
  (∀ t, v129616 {P | c.v599583 P ≤ t} → Over A (B * t)) ∧ ∀ (r : ℕ) (P : Fin r → v542217 A), LinearIndependent ℤ P →
    v129616 (Set.range P) → Over A ((B * r) ^ r * c.v675756 P)

end w249175.Poly
