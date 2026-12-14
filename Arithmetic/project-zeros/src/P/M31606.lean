module
public import P.M75473
public import P.M04769

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w784141

open w883580 w920300.w771498

open Classical

def w881689 (η β : ℝ) (r h₀ : ℕ) (x : Fin (w021946 β r + 1) × Fin (2 ^ h₀)) (k : ℤ) : ℕ :=
  ((Finset.range r).filter fun ν =>
    ((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * w719490 1 η β r (x.1 : ℕ) ν k).card

def w857495 (β : ℝ) (r h₀ : ℕ) : Type :=
  {x : Fin (w021946 β r + 1) × Fin (2 ^ h₀) //
    ((x.1 : ℕ) : ℝ) ≤ β * w021946 β r / 20 ∧ ((x.2 : ℕ) : ℝ) + 1 ≤ β * 2 ^ h₀ / 70}

instance (β : ℝ) (r h₀ : ℕ) : Fintype (w857495 β r h₀) := by
  unfold w857495; infer_instance

instance (β : ℝ) (r h₀ : ℕ) : DecidableEq (w857495 β r h₀) := by
  unfold w857495; infer_instance

abbrev w949598 (Φ : Type) (β : ℝ) (r h₀ : ℕ) : Type := Φ × w857495 β r h₀

def w634396 (η β : ℝ) (r h₀ : ℕ) {Φ : Type} (α : w949598 Φ β r h₀) : ℤ → ℕ :=
  w881689 η β r h₀ α.2.1

def w060401 (K : ℝ) (n : ℕ) : ℕ := ⌈K * Real.logb 2 n⌉₊

def w508161 {Φ : Type} {β : ℝ} {r h₀ : ℕ} (φ : Φ) (i : Fin (r + 1)) (x : w857495 β r h₀) :
    w949598 Φ β r h₀ × Fin (r + 1) :=
  ((φ, x), ⟨r - i, by omega⟩)

end w920300.v468098.w784141
