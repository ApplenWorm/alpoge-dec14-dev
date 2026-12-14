module

public import P.M34069
public import P.M04769

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w134335

open w920300.w771498 w920300.v599355

abbrev w908730 (m r : ℕ) (Λ : Type) : Type := {α : Λ × Fin (m + 1) // 1 ≤ (α.2 : ℕ) ∧ (α.2 : ℕ) + r < m}

def w154837 {m r : ℕ} {Λ : Type} (f : Λ → ℤ → ℕ) : w761229 m r Λ ⊕ w908730 m r Λ → ℤ → ℕ :=
  Sum.elim (w285698 f) (fun i => w928885 m f i.1)

end w920300.v599355.w134335
