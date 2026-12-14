import P.M76958
import P.M26497

set_option autoImplicit false
noncomputable section
namespace w399838.U
open w581521 w581521.w063846 MvPolynomial
open w299695 (w981314)

def w343934 : Prop := ∀ F, w290201 F → ∀ (D : w063846) (C : D.v410370) R, w224615 D R → w102596 C → w387379 D (C.θ 3) fun d => w733626 F (d + R)
def w438378 : Prop := w101355 → w280213 → w410146 → w369628 → w399838.F.w007567 → w399838.F.w662694 → w343934
def w595331 : Prop := ∀ (D : w063846) (C : D.v410370) b (c : ℕ → ℕ) (r : ℕ) (θ' : Fin r → w196953 D.L D.y₀ → ℂ) ζ a, w524132 b → w536022 C 3 b → a ≤ b → Monotone c →
  v827334 D.L D.y₀ θ' 3 b ζ → w399838.F.w534253 D (C.θ 3) θ' ζ a → (∀ δ V, w981314 D.X (C.θ 3) Set.univ δ V → w950676 D (C.θ 3) Set.univ (c δ) V) →
  w931419 D.L D.y₀ (w499190 D.L D.y₀ 3) fun δ => A 1 (c δ + b)
def w673151 : Prop := ∀ n (L : w148367 n), ∀ J ∈ w715738 L, ∀ Λ Γ i (c : ℕ → ℕ), w524132 i → v185394 L J Λ i → v185394 L J Γ i → Monotone c →
  w931419 L J Λ c → w931419 L J Γ fun δ => A 1 (c (A 1 (δ + i)) + i)
def w408297 : Prop := w343934 → w980537 → w595331 → w673151 → w397094 → ∀ F, w290201 F → w937554 F → w237394

end w399838.U
