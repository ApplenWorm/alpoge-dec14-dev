import P.M65479
import P.M26497

set_option autoImplicit false
noncomputable section
namespace w399838.G
open w581521

def w167898 : Prop := ∀ (D : w063846) R, w524132 R → v721114 D.L R → ∀ U y X, D.w668408 U y → D.w457948 U y ≤ D.sd y → w234091.w591806 U X →
  w234091.w591806 (D.v804134 y) ((X + 2) ^ A 9 R)
def w447751 : Prop := w234091.w335149 fun D D' E e => ∀ R, w524132 R → E.n ≤ R → ∀ (G : w508236 E.n) (X : ℕ), w234091.w591806 G X → (∀ b, w234091.v780494 e 0 b ∈ G → b = 0) →
  ∃ N : ℕ, 0 < N ∧ N ≤ (X + 2) ^ A 9 R ∧ ∀ (a : w295602 D.n ℤ) (b : w295602 D'.n ℚ), w234091.v780494 e (w684624 a) b ∈ G → ∃ t, (N : ℚ) • b = w684624 t
def w397094 : Prop := ∀ n (L : w148367 n), ∀ J ∈ w715738 L, ∀ J' ∈ v202846 L J, ∀ M R r (θ' : Fin r → w196953 L J' → ℂ) ζ k,
  v827334 L J' θ' M R ζ → w726491 L J' θ' M ζ k → ∃ θ : Fin r → w196953 L J → ℂ, v827334 L J θ M R ζ ∧ w726491 L J θ M ζ k
def w424917 : Prop := w399838.F.w007567 → w399838.F.w662694 → w167898 → w447751 → w397094 → ∀ F, w290201 F → w937554 F → v227629

end w399838.G
