import P.M11866

set_option autoImplicit false
noncomputable section
namespace w399838
open w581521 MvPolynomial

variable {n : ℕ} (L : w148367 n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → w196953 L J₀ → ℂ)

def w545457 (M : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), w499190 L J₀ M ≤ Γ → Γ ≤ w499190 L J₀ 1 → ∀ V, v556251 L J₀ Γ V → ∀ b, w838303 L J₀ θ b V →
    {W | w061664 L J₀ Γ V W}.Finite ∧ {W | w061664 L J₀ Γ V W}.ncard ≤ c b ∧ ∀ W, w061664 L J₀ Γ V W → w838303 L J₀ θ (c b) W ∧
      (dim L J₀ Γ W = 0 → ∀ x ∈ v439092 L J₀ θ W, ∀ i j,
        ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ w117227 (c b) P ∧ aeval (fun _ => x i / x j) P = 0)

def w075803 : Prop := v783589 fun {n} L J₀ M s => ∃ (r : ℕ) (θ : Fin r → w196953 L J₀ → ℂ), ∃ ζ, v827334 L J₀ θ M (w927159 s) ζ ∧
  v475981 L J₀ θ M ζ (w131897 n (w927159 (w927159 s))) (w927159 (w927159 s)) ∧ v519074 L J₀ θ M (fun ω => w927159 (ω + s)) ∧
    w545457 L J₀ θ M fun b => w927159^[12] (b + s)

end w399838
