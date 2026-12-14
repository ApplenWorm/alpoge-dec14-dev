import P.M12759

set_option autoImplicit false
namespace w399838
open w581521

def w855390 : Prop := v783589 fun {n} L J₀ M s => ∀ Γ, v185394 L J₀ Γ s → ∀ (r : ℕ) (θ : Fin r → w196953 L J₀ → ℂ) ζ,
  w620157 L J₀ θ (Γ ⊓ w499190 L J₀ M) s ζ → ∃ ξ, w620157 L J₀ θ (Γ ⊓ w499190 L J₀ M) (w927159 s) ξ ∧
    w205981 L J₀ θ Γ ξ (w131897 n (w927159 (w927159 s))) (w927159 (w927159 s)) ∧ w073293 L J₀ θ M (fun ω => w927159 (ω + w927159 s)) ∧
      w854754 L J₀ θ Γ fun b => w927159^[12] (b + s)

end w399838
