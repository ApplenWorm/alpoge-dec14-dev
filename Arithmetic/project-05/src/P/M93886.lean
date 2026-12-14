module
public import P.M96122

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

def w914527 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K) (x : Fin n → K), 0 ≤ w306717 L x

def w354325 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K), 1 ≤ n → n ≤ q → w260685 L →
    ∀ j, L j ≠ 0

def w560610 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K), 1 ≤ n → n < q → w260685 L →
    ∀ x : Fin n → K, x ≠ 0 → (∀ j, L j ⬝ᵥ x ≠ 0) →
    ∃ (T : Finset (FinitePlace K)) (w254510 : InfinitePlace K → Fin n → Fin q) (w461042 : FinitePlace K → Fin n → Fin q),
      v249888 L T w254510 w461042 ∧
      (q : ℝ) * v818239 x ≤ w032363 L T w254510 w461042 x + w306717 L x -
        (n.choose 2 : ℝ) * (Real.log (w285502 T) / (Module.finrank ℚ K : ℝ)) + C n q * w767044 L

def w559087 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (n q d t : ℕ) : ℕ :=
  max (A n q d (2 * t + 1)) (2 * (t + 1) * C n q + 1)

end w439130.v447140.v804606
