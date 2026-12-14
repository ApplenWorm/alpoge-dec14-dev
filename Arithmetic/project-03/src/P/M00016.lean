module
public import P.M26121

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

def w438141 (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), w019829 k H a u →
    (∀ᶠ m in Filter.atTop, 0 ≤ u m) → ∀ m, N k H ≤ m → 0 ≤ u m

def w682054 (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), w019829 k H a u →
    (∀ m ≤ N k H, 0 ≤ u m) → ∀ m, 0 ≤ u m

def w571622 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  w283715 A → w937905 C →
    w438141 (w707927 A C) ∧ w682054 (w114975 A C)

def w143279 : Prop :=
  w797821 → ∀ C : ℕ × ℕ → ℕ, Computable C → w937905 (fun n d => C (n, d)) →
    ∃ N N' : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ N' ∧ w438141 N ∧
      w682054 N'

end w439130.v447140.v804606
