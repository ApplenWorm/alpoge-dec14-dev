import P.M97678

set_option autoImplicit false
noncomputable section
namespace w399838
open w581521 MvPolynomial

variable {n : ℕ} (L : w148367 n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → w196953 L J₀ → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def w854754 (c : ℕ → ℕ) : Prop :=
  ∀ V, v556251 L J₀ Γ V → ∀ b, w838303 L J₀ θ b V →
    {W | w061664 L J₀ Γ V W}.Finite ∧ {W | w061664 L J₀ Γ V W}.ncard ≤ c b ∧ ∀ W, w061664 L J₀ Γ V W → w838303 L J₀ θ (c b) W ∧
      (dim L J₀ Γ W = 0 → ∀ x ∈ v439092 L J₀ θ W, ∀ i j,
        ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ w117227 (c b) P ∧ aeval (fun _ => x i / x j) P = 0)

def w771144 : Prop := v783589 fun {n} L J₀ M s => ∀ Γ, v185394 L J₀ Γ s → ∃ (r : ℕ) (θ : Fin r → w196953 L J₀ → ℂ), ∃ ζ,
  w620157 L J₀ θ (Γ ⊓ w499190 L J₀ M) (w927159 s) ζ ∧ w205981 L J₀ θ Γ ζ (w131897 n (w927159 (w927159 s))) (w927159 (w927159 s)) ∧
    w073293 L J₀ θ M (fun ω => w927159 (ω + w927159 s)) ∧ w854754 L J₀ θ Γ fun b => w927159^[12] (b + s)

end w399838
