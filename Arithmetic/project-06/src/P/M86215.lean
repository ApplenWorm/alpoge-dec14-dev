module
public import P.M58801
public import P.M24238

@[expose] public section

namespace w439130.w966260.w451509
open w357961.w560388.w846893

def w713551 : Prop :=
  ∀ (S N₁ p : ℕ) [Fact p.Prime], w016447 S N₁ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : v129527 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ w548977 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ w016447 S N₁ ∧ w199037 p dep K h ∈ w652669 p (2 * S) Q

end w439130.w966260.w451509
