module
public import P.M00584

@[expose] public section

noncomputable section
namespace w439130.v262029.w451509.w402570
open w313156 NumberField Height MvPolynomial Module w439130.V.v878938
open Fintype (card)

def w407461 (S : System) (lead : S.B → S.σ) (d : ℕ) (ε : ℝ) (e : ℕ) (C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.v724991 x v → S.w192684 lead x → S.w536890 e x ∨ logHeight (S.w349835 v) ≤ w439130.V.w402570.rhs S ε C x

def w846425 (G : ℕ → ℕ) : Prop :=
  ∀ (S : System) (lead : S.B → S.σ) (n d : ℕ), S.w892719 lead → card (S.σ ⊕ S.ν) ≤ n → (∀ i, v721114 S.β n (S.ρ i)) →
    w407461 S lead d (1 / (n + 1)) (G (n + d)) (G (n + d))

def w981651 (G : ℕ → ℕ) : ℕ → ℕ := G^[99 ^ 3]

def w838160 (G : ℕ → ℕ) (d n : ℕ) : ℕ := w981651 G (n + d)

end w439130.v262029.w451509.w402570
