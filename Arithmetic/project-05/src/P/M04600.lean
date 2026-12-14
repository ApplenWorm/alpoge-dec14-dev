module
public import P.M66058

@[expose] public section

namespace w439130.w409989.w451509

def w932438 : Prop :=
  ∀ (P : ℕ → Prop) (q : ℕ), 0 < q → (∀ m, P (m + q) ↔ P m) → ∀ N : ℕ,
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m}.ncard : ℝ) - ({m : ℕ | m < q ∧ P m}.ncard : ℝ) / q * N| ≤
      2 * q

def w561676 : Prop :=
  ∀ z g m : ℕ, w543644 z g (m + z.factorial ^ 2) ↔ w543644 z g m

def w133404 : Prop :=
  ∀ z g N : ℕ, 1 ≤ z → 1 ≤ g →
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ w653881 m = g}.ncard : ℝ) -
        ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ w543644 z g m}.ncard : ℝ)| ≤
      ((g : ℝ) + 1) * ((N : ℝ) / z + Real.sqrt (N + g))

def w137027 : Prop := w863441 → w457500 → w133404

def w531007 : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∀ j N N' : ℕ, w480848 g j ≤ N → w480848 g j ≤ N' →
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ w653881 m = g}.ncard : ℝ) / N -
        ({m : ℕ | 1 ≤ m ∧ m ≤ N' ∧ Squarefree m ∧ w653881 m = g}.ncard : ℝ) / N'| ≤
      1 / ((j : ℝ) + 1)

def w254267 : Prop :=
  w932438 → w561676 → w133404 → w531007

end w439130.w409989.w451509
