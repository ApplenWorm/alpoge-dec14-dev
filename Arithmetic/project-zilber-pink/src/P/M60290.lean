import P.M59887
import P.M06243
import P.M80413

set_option autoImplicit false
noncomputable section
namespace w581521.v405338
open w581521.w964983 (w488775)

def w275580 : Prop := ∀ (D : w063846) Γ (M : ℕ), 0 < M → D.w499190 M ≤ Γ → Γ ≤ D.w499190 1 → ∃ (r k : ℕ) (u : w295602 D.n ℝ → Fin r → ℂ),
  w963519 D Γ k u ∧ (∀ i, w488775 D k fun y => u y i) ∧ ∀ y, D.w296332 y → ∀ i j, IsAlgebraic ℚ (u y i / u y j)
def w198690 : Prop := w579524 → w964983.w731612 → H.w790329 → F.w600746 → Nonempty w911996 → w275580

end w581521.v405338
