module
public import P.M23309

@[expose] public section

noncomputable section
namespace w439130.w966260.Core
open w439130

def w166550 : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → ∃ J₀ Q : ℕ, v285448 ι κ φ n s k J₀ Q

theorem w476895 {w468242 : ℕ → ℕ} (hM : v700657) (hC : w574104 w468242) : w166550 := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 w911673
  obtain ⟨𝒯, hT, h⟩ := hC ι κ φ n s k h1 h2 h3 h4 h5 w911673
  obtain ⟨J₀, Q, hH⟩ := w019570 hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩

end w439130.w966260.Core
