module
public import P.M41196

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

def w711133 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (w254510 : InfinitePlace K → Fin n → Fin R) (w461042 : FinitePlace K → Fin n → Fin R) (x : Fin n → K), x ≠ 0 →
    (∀ w i, L (w254510 w i) ⬝ᵥ x ≠ 0) → (∀ v ∈ T, ∀ i, L (w461042 v i) ⬝ᵥ x ≠ 0) →
      0 < lhs L T w254510 w461042 x ∧
        Real.log (lhs L T w254510 w461042 x) = -((Module.finrank ℚ K : ℝ) * w032363 L T w254510 w461042 x)

def w808035 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 → 0 < w126728 x

def w672945 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)),
    0 ≤ w224273 L ∧ 0 ≤ Real.log |(discr K : ℝ)| ∧ 0 ≤ Real.log (w285502 T) ∧ ∀ r, v818239 (L r) ≤ w224273 L

def w108576 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 2 ≤ n → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
    w820413 x → ∃ (T : Finset (FinitePlace K)) (w254510 : InfinitePlace K → Fin n → Fin (n + 1))
      (w461042 : FinitePlace K → Fin n → Fin (n + 1)), v249888 (w865166 n) T w254510 w461042 ∧
      Real.log (w285502 T) / (Module.finrank ℚ K : ℝ) = w655385 x ∧
      ((n : ℝ) + 1) * v818239 x - n * Real.log n ≤ w032363 (w865166 n) T w254510 w461042 (fun j : Fin n => x j.succ)

def w112082 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
    w820413 x →
      v818239 (fun j : Fin n => x j.succ) ≤ v818239 x ∧ v818239 x ≤ v818239 (fun j : Fin n => x j.succ) + Real.log n

def w602839 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), w767044 (w865166 (K := K) n) = 1 + Real.log |(discr K : ℝ)|

def w042294 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  max (A n R d (2 * t + 1)) (2 * (t + 1) * n.choose 2 + 1)

def w645805 (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  A n d ((t + 1) * (n.choose 2 + 1)) + 2 * n * n

end w439130.v447140.v804606
