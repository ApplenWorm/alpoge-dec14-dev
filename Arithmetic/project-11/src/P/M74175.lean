import P.M23309

section

noncomputable section
namespace w439130.w966260.Core
open w439130

def w166550 : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → ∃ J₀ Q : ℕ, v285448 ι κ φ n s k J₀ Q

end w439130.w966260.Core
