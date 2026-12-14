import P.M59887
import P.M06243

set_option autoImplicit false
noncomputable section
namespace w581521.v405338
open w581521.v568754
open w581521.w964983 (w488775)

def w167898 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ U y X, D.w668408 U y → D.w457948 U y ≤ D.sd y → w234091.w591806 U X → w234091.w591806 (D.v804134 y) ((X + 2) ^ c)
def w474241 : Prop := F.w311857 → F.w973823 → F.w814132 → F.w753698 → w234091.w792789 → w234091.w481345 → w167898
def w974965 : Prop := ∀ (D : w063846) Γ, v724242 D.L D.y₀ Γ →
  ∃ (r k : ℕ) (u : w295602 D.n ℝ → Fin r → ℂ), w963519 D Γ k u ∧ ∀ i, w488775 D k fun y => u y i
def w205176 : Prop := w579524 → w967127 → w974965

end w581521.v405338
